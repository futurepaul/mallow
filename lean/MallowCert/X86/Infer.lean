import MallowCert.X86.Check
import Std.Data.TreeSet.Basic

/-! Untrusted proposal of dense x86 invariants. Only the existing closed checker
    decides whether to release a certificate. -/
namespace MallowCert
namespace X86Infer

private abbrev Ren := List (ValId × ValId)

private def lengthIds : RegCap → List ValId
  | .sliceRegion _ n .. => [n]
  | _ => []

private def lengths (a : AbsState) : List ValId :=
  (Reg.all.flatMap (fun r => lengthIds (a.regCaps r)) ++
    a.slots.flatMap (fun s => lengthIds s.cap)).eraseDups

private def flagIds : FlagFact → List ValId
  | .cmpVals _ x y => [x, y]
  | .cmpImm _ x _ | .testSelf _ x => [x]
  | .none => []

private def roots (a : AbsState) : List ValId :=
  (Reg.all.flatMap (fun r => a.regVals r :: lengthIds (a.regCaps r)) ++
   a.slots.flatMap (fun s => s.vid :: lengthIds s.cap) ++ flagIds a.flags)

/-- A hint maps target IDs back to predecessor IDs. The ABI inputs, including
    stack arguments, keep their names even when their registers are reused. -/
private def rename (pinned : Nat) (src tgt : AbsState) : Ren := Id.run do
  let mut ren := []
  for r in Reg.all do
    ren := (tgt.regVals r, src.regVals r) :: ren
    ren := (lengthIds (tgt.regCaps r)).zip (lengthIds (src.regCaps r)) ++ ren
  for t in tgt.slots do
    if let some s := src.slots.find? (·.off == t.off) then
      ren := (t.vid, s.vid) :: (lengthIds t.cap).zip (lengthIds s.cap) ++ ren
  ren := ren ++ (flagIds tgt.flags).zip (flagIds src.flags)
  return (ren.filter fun (x, y) => x != y && x ≥ pinned).eraseDups

/-- Keep one otherwise dead neighbour when it supplies a tighter numeric
    bound than the live endpoint's interval. -/
private def neighbours (a : AbsState) (live : List ValId) : List DiffEdge := Id.run do
  let mut upper : List (ValId × Nat × DiffEdge) := []
  let mut lower : List (ValId × Nat × DiffEdge) := []
  -- Prefer an equally tight live witness. Otherwise each trip around a
  -- loop can retain a different dead alias of the same live bound.
  let (direct, rest) := a.diffs.partition fun d => live.contains d.lhs && live.contains d.rhs
  for d in direct ++ rest do
    let l := live.contains d.lhs
    let r := live.contains d.rhs
    if l then
      let hi := (a.getInterval d.rhs).hi
      let k := hi.toNat - d.offset
      if hi != Interval.full.hi && hi.toNat ≥ d.offset && k < (a.getInterval d.lhs).hi.toNat &&
          !upper.any (fun p => p.1 == d.lhs && p.2.1 ≤ k) then
        upper := (d.lhs, k, d) :: upper.filter (·.1 != d.lhs)
    if r then
      let k := (a.getInterval d.lhs).lo.toNat + d.offset
      if k < 2^64 && k > (a.getInterval d.rhs).lo.toNat &&
          !lower.any (fun p => p.1 == d.rhs && p.2.1 ≥ k) then
        lower := (d.rhs, k, d) :: lower.filter (·.1 != d.rhs)
  return (upper.filterMap fun (_, _, d) => if live.contains d.rhs then none else some d) ++
    (lower.filterMap fun (_, _, d) => if live.contains d.lhs then none else some d)

/-- Facts are newest first. A full range also shadows any earlier entry. -/
private def restrictFacts [BEq α] (ids : Std.HashSet ValId) (unknown : α)
    (facts : List (ValId × α)) : List (ValId × α) := Id.run do
  let mut todo := ids
  let mut kept := []
  for (v, x) in facts do
    if todo.contains v then
      todo := todo.erase v
      if x != unknown then kept := (v, x) :: kept
  return kept

private def prune (a : AbsState) : AbsState := Id.run do
  -- Any incoming register may occur in the procedure's return contract.
  let live := roots a ++ Reg.all.map Reg.toNat
  let maskPrefixes := a.maskPrefixes.filter fun p => p.k.isSome || live.contains p.vid
  let live := live ++ maskPrefixes.flatMap fun p => [p.vid, p.count]
  -- A guarded cursor (including a spill slot) can outlive both the byte
  -- limit and its input, e.g. (len - 5) * 8. Keep the product as an
  -- upper-bound witness and root its input before eliminating dead IDs.
  let scaledBy := a.scaledBy.filter fun s => live.contains s.scaled ||
    (a.diffs.any fun d => d.rhs == s.scaled && live.contains d.lhs)
  let live := live ++ scaledBy.map (·.scaled)
  let near := (a.diffs.filter fun d => live.contains d.rhs).map (·.lhs)
  let sums := a.sums.filter fun s =>
    live.contains s.a || (live.contains s.b && (live.contains s.sum || near.contains s.sum))
  let live := live ++ scaledBy.map (·.idx) ++ sums.flatMap fun s => [s.a, s.b, s.sum]
  let dead := Core.DiffGraph.deadIds live a.diffs
  let mut diffs := a.diffs
  let mut ids := live
  if dead.isEmpty then
    -- All retained edges are already direct witnesses.
    if diffs.length > 32 then diffs := Core.DiffGraph.tighten diffs
    diffs := diffs.filter fun d => d.lhs != d.rhs
  else
    let extra := neighbours a live
    for v in dead do
      diffs := (Core.DiffGraph.eliminate diffs v).take maxFacts
    -- Only shortcuts can exceed the checker's path budget.
    diffs := diffs.filter (fun d => d.lhs != d.rhs && edgeLe d.lhs d.rhs d.offset a.diffs) ++ extra
    ids := live ++ extra.flatMap fun d => [d.lhs, d.rhs]
  let wanted := Std.HashSet.ofList ids
  return { a with
    intervals := restrictFacts wanted Interval.full a.intervals
    tnums := restrictFacts wanted Tnum.unknown a.tnums
    diffs := diffs.take maxFacts, sums, scaledBy, maskPrefixes
    sext32 := a.sext32.filter wanted.contains }

private def joinCap (a b : RegCap) : RegCap :=
  if capSubsumed a b [] then b else if capSubsumed b a [] then a else
  match a, b with
  | .ptrRegion r n w f, .ptrRegion s m u g =>
    if r == s && f == g then .ptrRegion r (min n m) (w && u) f else .rawPtr
  | .sliceRegion r l n w g, .sliceRegion s k m u h =>
    if r == s && l == k && n == m then .sliceRegion r l n (w && u) (g && h) else .rawPtr
  | _, _ => .rawPtr

/-- One fresh name per distinct pair preserves aliases between registers and
    spill slots. Unchanged names need no table entry. -/
private structure Phi where
  id : ValId
  left : ValId
  right : ValId

private def lookup (ps : List Phi) (x y : ValId) : Option ValId :=
  if x == y then some x else (ps.find? fun p => p.left == x && p.right == y).map (·.id)

private def joinInterval (widen : Bool) (limit : Option (BitVec 64)) (x y : Interval) : Interval :=
  if !widen then x.join y else
  let hi := if y.hi ≤ x.hi then x.hi else
    match limit with
    | some k => if y.hi ≤ k then k else Interval.full.hi
    | none => Interval.full.hi
  ⟨if y.lo < x.lo then 0 else x.lo, hi⟩

private def joinTnum (widen : Bool) (x y : Tnum) : Tnum :=
  let j := x.join y
  if !widen || x == y then j else
  -- Widen all but the common trailing zeros.
  let bits := j.val ||| j.mask
  ⟨0, bits ||| -bits⟩

private def latchLimit (latch : Option Cond) (f : FlagFact) (v : ValId) : Option (BitVec 64) := do
  let .cmpImm w lhs imm := f | none
  guard (lhs == v)
  let k := readBits w imm
  match latch with
  | some .ltU => return if k == 0 then 0 else k - 1
  | some .leU => return k
  | _ => none

/-- Compute maxDiffSlack's eight relaxations once per source, shared by
    every candidate destination. relaxStep only ever prepends improvements. -/
private def slacks (edges : List DiffEdge) (src : ValId) : List (ValId × Nat) := Id.run do
  let mut best := [(src, 0)]
  for _ in [:8] do
    let next := relaxStep edges best
    if next.length == best.length then break
    best := next
  return best

/-- Project both edge sets through the join, including split aliases. An
    endpoint may have a direct edge on one side and only a path on the other. -/
private def joinDiffs (ps : List Phi) (a b out : AbsState) (widen : Bool) : List DiffEdge := Id.run do
  if a.diffs.isEmpty && b.diffs.isEmpty then return []
  let project (side : Phi → ValId) (v : ValId) :=
    v :: (ps.filter (fun p => side p == v)).map (·.id)
  let candidates (side : Phi → ValId) (ds : List DiffEdge) := ds.flatMap fun d =>
    (project side d.lhs).flatMap fun l => (project side d.rhs).map fun r => (l, r)
  let left := ps.map fun p => (p.id, p.left)
  let right := ps.map fun p => (p.id, p.right)
  -- Even a register initially identical to the length can split off at
  -- the latch. Recover its strict/non-strict bound from paths on both arms.
  let bounds := (lengths out).flatMap fun len => Reg.all.map fun r => (out.regVals r, len)
  let pairs := candidates Phi.left a.diffs ++ candidates Phi.right b.diffs ++ bounds
  let mut ds := []
  let mut seen : Std.HashSet (ValId × ValId) := {}
  let mut cache : Std.HashMap ValId (List (ValId × Nat) × List (ValId × Nat)) := {}
  for (x, y) in pairs do
    if x == y || seen.contains (x, y) then continue
    seen := seen.insert (x, y)
    let (ls, rs) ← match cache[x]? with
      | some paths => pure paths
      | none =>
        let paths := (slacks a.diffs (applyRen left x), slacks b.diffs (applyRen right x))
        cache := cache.insert x paths
        pure paths
    let some (_, i) := ls.find? (·.1 == applyRen left y) | continue
    let some (_, j) := rs.find? (·.1 == applyRen right y) | continue
    -- Widen decreasing slack through powers of two. This preserves strict
    -- bounds on spills and useful gaps below a slice length, even if one
    -- arm found a stronger path through an impossible branch.
    let slack := if widen && 0 < j && j < i then 2 ^ j.log2 else min i j
    ds := DiffEdge.mk x y slack :: ds
  return ds

private def common (xs : List α) (ys : List α) (merge : α → α → Option α) : List α :=
  xs.filterMap fun x => ys.findSome? (merge x)

private def join (a b : AbsState) (widen : Bool) (latch : Option Cond) : AbsState := Id.run do
  let both : List (Slot × Slot) := a.slots.filterMap fun s => (b.slots.find? (·.off == s.off)).map (s, ·)
  let pairs := (Reg.all.map (fun r => (a.regVals r, b.regVals r)) ++
    both.map (fun p => (p.1.vid, p.2.vid))).filter (fun (x, y) => x != y)
  let first := max a.nextVal b.nextVal
  let ps := pairs.eraseDups.zipIdx.map fun ((x, y), i) => Phi.mk (first + i) x y
  let name := lookup ps
  let slots := both.map fun (s, t) =>
    Slot.mk s.off ((name s.vid t.vid).getD s.vid) (joinCap s.cap t.cap)
  let sums := common a.sums b.sums fun x y => do
    return ⟨← name x.a y.a, ← name x.b y.b, ← name x.sum y.sum⟩
  let scaledBy := common a.scaledBy b.scaledBy fun x y => do
    guard (x.stride == y.stride && x.extra == y.extra)
    return ⟨← name x.scaled y.scaled, ← name x.idx y.idx, x.stride, x.extra⟩
  let maskPrefixes := common a.maskPrefixes b.maskPrefixes fun x y => do
    guard (decide (x.k = y.k) && x.bits == y.bits)
    return ⟨x.k, ← name x.vid y.vid, ← name x.count y.count, x.bits⟩
  let out : AbsState := {
    regVals := fun r => (name (a.regVals r) (b.regVals r)).getD (a.regVals r)
    regCaps := fun r => joinCap (a.regCaps r) (b.regCaps r)
    slots, sums, scaledBy, maskPrefixes, diffs := []
    flags := if a.flags == b.flags then a.flags else .none
    rdxSignExt := if a.rdxSignExt == b.rdxSignExt then a.rdxSignExt else none
    liveRegs := a.liveRegs.filter b.liveRegs.contains
    pending := a.pending.filter b.pending.contains
    spDelta := a.spDelta, initBytes := min a.initBytes b.initBytes
    nextVal := first + ps.length, intervals := [], tnums := [] }
  -- A non-phi name without a left fact joins to the unknown fact.
  let ids := (ps.map (·.id) ++ a.intervals.map Prod.fst ++ a.tnums.map Prod.fst ++ a.sext32).eraseDups
  let out := out.flatten
  let mut joined := { out with diffs := joinDiffs ps a b out widen }
  for v in ids do
    let p := (ps.find? (·.id == v)).getD ⟨v, v, v⟩
    let iv := joinInterval widen (latchLimit latch b.flags p.right)
      (a.getInterval p.left) (b.getInterval p.right)
    let tn := joinTnum widen (a.getTnum p.left) (b.getTnum p.right)
    if iv != Interval.full then joined := { joined with intervals := (v, iv) :: joined.intervals }
    if tn != Tnum.unknown then joined := { joined with tnums := (v, tn) :: joined.tnums }
    if a.sext32.contains p.left && b.sext32.contains p.right then
      joined := { joined with sext32 := v :: joined.sext32 }
  return prune joined

/-- The checker propagates slack across an addition only from a direct edge.
    After testing i < limit, expose i + (1 + k) ≤ len from limit + k ≤ len.
    The incoming edge checker can rederive this by a two-hop path. -/
private def exposeSlack (raw post : AbsState) (pruned : Bool) : AbsState × Bool := Id.run do
  let d :: ds := raw.diffs | return (post, pruned)
  if d.offset != 1 || d.lhs == d.rhs then return (post, pruned)
  let lens := lengths post
  let mut added := []
  for e in ds do
    if e.lhs == d.rhs && e.rhs != d.lhs && e.offset > 0 && lens.contains e.rhs &&
        !post.diffs.any (fun f => f.lhs == d.lhs && f.rhs == e.rhs && f.offset > e.offset) &&
        !added.any (fun f => f.lhs == d.lhs && f.rhs == e.rhs && f.offset > e.offset) then
      added := ⟨d.lhs, e.rhs, e.offset + 1⟩ :: added
  if added.isEmpty then return (post, pruned)
  -- Adding edges breaks structural equality with raw, so checkInsn will scan
  -- every entry in intervals and tnums. Prune shadowed facts first.
  let base := if pruned then post else prune raw
  return ({ base with diffs := added ++ base.diffs }, true)

private structure Edge where
  target : Nat
  branch : Bool
  post : Expanded

private def edges (globals : List GlobalSpec) (pc : Nat) (a : Expanded) (i : Insn) :
    Option (List Edge) := do
  match i with
  | .ret | .trap | .tailCallTable .. => return []
  | .jmp t => return [⟨t, true, a⟩]
  | .jcc c t =>
    -- Refinement can change register capabilities.
    return [⟨pc+1, false, { state := refineCond a.state c false }⟩,
            ⟨t, true, { state := refineCond a.state c true }⟩]
  | .jmpTable _ scratch base d ts =>
    let post : Expanded := { state := a.state.writeScalars scratch base }
    return (d :: ts.toList).eraseDups.map fun t => ⟨t, true, post⟩
  | _ => return [⟨pc+1, false, ← a.fallStep globals i⟩]

/-- A contradictory immediate comparison may move an interval endpoint
    outwards (there is no bottom state). Let the flags refine a separate
    copy in that case. The incoming hint maps it back to the tested value. -/
private def needsSplit (i : Insn) (a : AbsState) (cyclic : Bool) (pinned : Nat) : Bool := Id.run do
  let .jcc c _ := i | return false
  let .cmpImm _ v _ := a.flags | return false
  -- A changing loop counter still needs the guard on later iterations.
  if cyclic && v ≥ pinned then return false
  let iv := a.getInterval v
  return [true, false].any fun taken =>
    !((refineCond a c taken).getInterval v).subsumedBy iv

private def splitCompared (a : AbsState) : AbsState := Id.run do
  let .cmpImm w v imm := a.flags | return a
  let iv := a.getInterval v
  let copy := a.nextVal
  let sums := a.sums.flatMap fun s =>
    (if s.a == v then [{ s with a := copy }] else []) ++
    (if s.b == v then [{ s with b := copy }] else [])
  return { a with
    flags := .cmpImm w copy imm, nextVal := copy + 1
    intervals := (copy, iv) :: a.intervals, tnums := (copy, a.getTnum v) :: a.tnums
    sums := sums ++ a.sums }

private def successors (pc : Nat) : Insn → List Nat
  | .trap => []
  | .jmpTable _ _ _ d ts => (d :: ts.toList).eraseDups.reverse
  | i => (fuelSucc pc i).reverse

/-- Iterative DFS marks actual back-edge targets, not every backwards jump
    in the layout. Each node contributes one exit and at most two entries. -/
private def loops (prog : Array Insn) (preds : Array (List Nat)) :
    Array Bool × Array Bool × Array Nat := Id.run do
  let mut order := []
  let mut heads := Array.replicate prog.size false
  let mut color := Array.replicate prog.size 0
  let mut stack := [(0, false)]
  for _ in [:3 * prog.size + 1] do
    let (pc, done) :: rest := stack | break
    stack := rest
    let some i := prog[pc]? | continue
    if done then
      color := color.set! pc 2
      order := pc :: order
    else if color[pc]! == 1 then heads := heads.set! pc true
    else if color[pc]! == 0 then
      color := color.set! pc 1
      stack := (successors pc i).map (·, false) ++ (pc, true) :: stack
  -- Reverse finishing order on the transpose gives the cyclic components,
  -- including rotated latches and loops with several exits.
  let mut cyclic := heads
  if heads.contains true then
    for root in order do
      if color[root]! != 2 then continue
      color := color.set! root 0
      let mut component := #[root]
      for k in [:prog.size] do
        let some v := component[k]? | break
        for p in preds[v]! do
          if color[p]! == 2 then
            color := color.set! p 0
            component := component.push p
      if component.size > 1 then
        for v in component do cyclic := cyclic.set! v true
  -- Unreachable components fall back to layout order.
  let mut rank := Array.replicate prog.size prog.size
  for pc in order, k in [:prog.size] do rank := rank.set! pc k
  return (heads, cyclic, rank)

abbrev Failure := Nat × String

private def predecessors (prog : Array Insn) : Except Failure (Array (List Nat)) := do
  let mut preds := Array.replicate prog.size []
  for i in prog, pc in [:prog.size] do
    for t in successors pc i do
      if t ≥ prog.size then throw (pc, s!"successor PC {t} outside procedure")
      preds := preds.modify t (pc :: ·)
  return preds

private def transferFailure : Insn → String
  | .stackLoad .. | .callerStackLoad .. => "invalid or uninitialized stack slot"
  | .ioSubmit .. | .ioReclaim .. => "I/O transfer requires a writable region"
  | .unsafeOp => "unsafe operation"
  | _ => "cannot derive fall-through invariant within fact limit"

/-- Only joins and split comparisons can change names. Keep their latest
    incoming edges so that a later join never needs to reschedule its inputs. -/
private def finish (entry : AbsState) (invs : Array (Option Expanded)) (hints : Array (List Edge)) :
    Array AbsState × Array Ren × Array Ren := Id.run do
  let states := invs.map fun a => (a.map Expanded.state).getD entry
  let mut fall := Array.replicate states.size []
  let mut branch := fall
  for es in hints, pc in [:states.size] do
    for e in es do
      let ren := rename entry.nextVal e.post.state (states.getD e.target entry)
      if e.branch then branch := branch.set! pc ren
      else fall := fall.set! pc ren
  return (states, fall, branch)

/-- Reverse postorder brings all forward inputs to a join before its first
    transfer. Back edges revisit only changed successors, with bounded fuel. -/
private def solve (globals : List GlobalSpec) (entry : AbsState) (prog : Array Insn)
    (preds : Array (List Nat)) : Except Failure (Array AbsState × Array Ren × Array Ren) := do
  let n := prog.size
  let (heads, cyclic, rank) := loops prog preds
  let mut invs : Array (Option Expanded) := Array.replicate n none
  let mut hints := Array.replicate n []
  let mut visits := Array.replicate n 0
  let mut queue : Std.TreeSet (Nat × Nat) lexOrd.compare := {}
  let mut seed := 0
  for _ in [:128 * n + 4096] do
    if queue.isEmpty then
      -- certifyProgram checks unreachable code too.
      for pc in [seed:n] do
        seed := pc + 1
        if invs[pc]!.isNone then
          invs := invs.set! pc (some { state := entry })
          queue := queue.insert (rank[pc]!, pc)
          break
      if queue.isEmpty then return finish entry invs hints
    let key := queue.min!
    queue := queue.erase key
    let pc := key.2
    let some initial := invs[pc]! | throw (pc, "missing predecessor state")
    let mut a := initial
    -- A later join can split a previously renamed alias. Reconcile the
    -- cached inputs at the join, without replaying their predecessor PCs.
    if visits[pc]! > 1 && !preds[pc]!.tail.isEmpty && (cyclic[pc]! || preds[pc]!.length > 2) then
      for _ in [:4] do
        let mut changed := false
        for p in preds[pc]! do
          for e in hints[p]! do
            if e.target != pc then continue
            let raw := e.post.state
            if subsumes raw a.state (rename entry.nextVal raw a.state) then continue
            a := { state := join a.state (prune raw) false none }
            if !a.state.bounded then throw (p, s!"invariant at PC {pc} exceeds fact limit")
            invs := invs.set! pc (some a)
            changed := true
        if !changed then break
    let some i := prog[pc]? | throw (pc, "missing instruction")
    let some outgoing := edges globals pc a i | throw (pc, transferFailure i)
    let mut keep := []
    for e in outgoing do
      let t := e.target
      let merge := !preds[t]!.tail.isEmpty
      if merge || t == 0 then keep := e :: keep
      let raw := e.post.state
      if let some prev := invs[t]! then
        let ren := if merge || t == 0 then rename entry.nextVal raw prev.state else []
        if subsumes raw prev.state ren then continue
        if t == 0 then throw (pc, "back edge does not preserve the entry invariant")
        if prev.state.spDelta != raw.spDelta then throw (pc, s!"inconsistent stack depth at PC {t}")
      let pruned := merge || e.branch || t % 32 == 0 || !raw.bounded
      let post := if pruned then prune raw else raw
      let (post, pruned) := if i matches .jcc .. then exposeSlack raw post pruned else (post, pruned)
      let mut next := { e.post with state := post }
      if merge then
        if let some prev := invs[t]! then
          let widen := (heads[t]! && t ≤ pc && visits[t]! ≥ 2) || visits[t]! ≥ 16
          let latch := match i with
            | .jcc c _ => if e.branch && heads[t]! then some c else none
            | _ => none
          next := { state := join prev.state post widen latch }
      -- A single input can reconsider a split after widening without
      -- merging an obsolete copy into the loop.
      else
        let some target := prog[t]? | throw (pc, "missing successor")
        if needsSplit target post cyclic[t]! entry.nextVal then
          let base := if pruned then post else prune post
          next := { next with state := splitCompared base }
          keep := e :: keep
      if !next.state.bounded then throw (pc, s!"invariant at PC {t} exceeds fact limit")
      invs := invs.set! t (some next)
      visits := visits.modify t (· + 1)
      queue := queue.insert (rank[t]!, t)
    hints := hints.set! pc keep
  throw ((queue.min?.map Prod.snd).getD 0, "invariant inference did not converge")

end X86Infer

open X86Infer in
/-- Unchecked candidate for the module checker. Keep a rejected candidate
    available for instruction diagnostics without checking every PC twice. -/
def inferProcCert.propose (maxRid : Nat) (globals : List GlobalSpec) (entry : AbsState)
    (callerArgs : List CallerArg) (arrays : List StackArray) (prog : Array Insn) :
    Except Failure Certificate := do
  if prog.isEmpty then throw (0, "empty procedure")
  if !entry.wf || !entry.bounded then throw (0, "malformed or oversized entry invariant")
  let preds ← predecessors prog
  let (invs, fallRens, branchRens) ← solve globals entry prog preds
  return { maxRid, globals, invs, fallRens, branchRens, callerArgs, arrays }

/-- Infer a local certificate for the already annotated program. As in
    Wire.bundleOf, callSafe carries the RetBound supplied by annotateCalls.
    Module certification must still check entry, links and stack budgets. -/
def inferProcCert (maxRid : Nat) (globals : List GlobalSpec) (entry : AbsState)
    (callerArgs : List CallerArg) (arrays : List StackArray) (prog : Array Insn) :
    Option Certificate :=
  (inferProcCert.propose maxRid globals entry callerArgs arrays prog).toOption.filter (certifyProgram prog)

theorem inferProcCert_certified {maxRid globals entry callerArgs arrays prog cert}
    (h : inferProcCert maxRid globals entry callerArgs arrays prog = some cert) :
    certifyProgram prog cert = true := by
  exact (Option.filter_eq_some_iff.mp h).2

end MallowCert
