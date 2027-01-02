/- Canonical Mallow PTX 8.5. A certificate covers one .entry and its entire
   declaration section. The decoder is deliberately partial: acceptance also
   requires byte equality with the rendering, including labels and headers. -/
import Std

namespace MallowCert.Ptx

inductive PtxType where
  | pred | b16 | b32 | b64 | u8 | u16 | u32 | u64 | s8 | s16 | s32 | s64 | f16 | f32 | v4_f32 | v4_u32
  deriving BEq, Repr, Inhabited

def PtxType.text : PtxType → String
  | .pred => "pred"
  | .b16 => "b16"
  | .b32 => "b32"
  | .b64 => "b64"
  | .u8 => "u8"
  | .u16 => "u16"
  | .u32 => "u32"
  | .u64 => "u64"
  | .s8 => "s8"
  | .s16 => "s16"
  | .s32 => "s32"
  | .s64 => "s64"
  | .f16 => "f16"
  | .f32 => "f32"
  | .v4_f32 => "v4.f32"
  | .v4_u32 => "v4.u32"

def PtxType.parse (s : String) : Option PtxType :=
  [.pred, .b16, .b32, .b64, .u8, .u16, .u32, .u64, .s8, .s16, .s32, .s64, .f16, .f32, .v4_f32, .v4_u32].find? fun v => v.text == s

inductive Op where
  | mov | neg | notOp | addOp | subOp | mulOp | mul_lo | mul_wide | mad_lo | divOp | rem | minOp | maxOp | andOp | orOp | xorOp | shl | shr | selp | add_rn | sub_rn | mul_rn | dp4a_s | dp4a_u | div_rn | fma_rn | rsqrt_approx | rcp_approx | ex2_approx | sqrt_rn | sin_approx | cos_approx | lg2_approx | sqrt_approx | absOp | add_ftz | sub_ftz | mul_ftz | div_ftz | fma_ftz | sqrt_ftz | min_ftz | max_ftz | neg_ftz | abs_ftz | clz | popc | brev
  deriving BEq, Repr, Inhabited

def Op.text : Op → String
  | .mov => "mov"
  | .neg => "neg"
  | .notOp => "not"
  | .addOp => "add"
  | .subOp => "sub"
  | .mulOp => "mul"
  | .mul_lo => "mul.lo"
  | .mul_wide => "mul.wide"
  | .mad_lo => "mad.lo"
  | .divOp => "div"
  | .rem => "rem"
  | .minOp => "min"
  | .maxOp => "max"
  | .andOp => "and"
  | .orOp => "or"
  | .xorOp => "xor"
  | .shl => "shl"
  | .shr => "shr"
  | .selp => "selp"
  | .add_rn => "add.rn"
  | .sub_rn => "sub.rn"
  | .mul_rn => "mul.rn"
  | .dp4a_s => "dp4a.s32"
  | .dp4a_u => "dp4a.u32"
  | .div_rn => "div.rn"
  | .fma_rn => "fma.rn"
  | .rsqrt_approx => "rsqrt.approx"
  | .rcp_approx => "rcp.approx"
  | .ex2_approx => "ex2.approx"
  | .sqrt_rn => "sqrt.rn"
  | .sin_approx => "sin.approx"
  | .cos_approx => "cos.approx"
  | .lg2_approx => "lg2.approx"
  | .sqrt_approx => "sqrt.approx"
  | .absOp => "abs"
  | .add_ftz => "add.rn.ftz"
  | .sub_ftz => "sub.rn.ftz"
  | .mul_ftz => "mul.rn.ftz"
  | .div_ftz => "div.rn.ftz"
  | .fma_ftz => "fma.rn.ftz"
  | .sqrt_ftz => "sqrt.rn.ftz"
  | .min_ftz => "min.ftz"
  | .max_ftz => "max.ftz"
  | .neg_ftz => "neg.ftz"
  | .abs_ftz => "abs.ftz"

  | .clz => "clz"
  | .popc => "popc"
  | .brev => "brev"

def Op.parse (s : String) : Option Op :=
  [.mov, .neg, .notOp, .addOp, .subOp, .mulOp, .mul_lo, .mul_wide, .mad_lo, .divOp, .rem, .minOp, .maxOp, .andOp, .orOp, .xorOp, .shl, .shr, .selp, .add_rn, .sub_rn, .mul_rn, .dp4a_s, .dp4a_u, .div_rn, .fma_rn, .rsqrt_approx, .rcp_approx, .ex2_approx, .sqrt_rn, .sin_approx, .cos_approx, .lg2_approx, .sqrt_approx, .absOp, .add_ftz, .sub_ftz, .mul_ftz, .div_ftz, .fma_ftz, .sqrt_ftz, .min_ftz, .max_ftz, .neg_ftz, .abs_ftz, .clz, .popc, .brev].find? fun v => v.text == s

inductive Cmp where
  | eq | ne | neu | lt | le | gt | ge
  deriving DecidableEq, BEq, Repr, Inhabited

def Cmp.text : Cmp → String
  | .eq => "eq"
  | .ne => "ne"
  | .neu => "neu"
  | .lt => "lt"
  | .le => "le"
  | .gt => "gt"
  | .ge => "ge"

def Cmp.parse (s : String) : Option Cmp :=
  [.eq, .ne, .neu, .lt, .le, .gt, .ge].find? fun v => v.text == s

inductive Special where
  | tid_x | tid_y | tid_z | ctaid_x | ctaid_y | ctaid_z | ntid_x | ntid_y | ntid_z | nctaid_x
  deriving BEq, Repr, Inhabited

def Special.text : Special → String
  | .tid_x => "tid.x"
  | .tid_y => "tid.y"
  | .tid_z => "tid.z"
  | .ctaid_x => "ctaid.x"
  | .ctaid_y => "ctaid.y"
  | .ctaid_z => "ctaid.z"
  | .ntid_x => "ntid.x"
  | .ntid_y => "ntid.y"
  | .ntid_z => "ntid.z"
  | .nctaid_x => "nctaid.x"

def Special.parse (s : String) : Option Special :=
  [.tid_x, .tid_y, .tid_z, .ctaid_x, .ctaid_y, .ctaid_z, .ntid_x, .ntid_y, .ntid_z, .nctaid_x].find? fun v => v.text == s

inductive Space where
  | global | global_cs | shared
  deriving BEq, Repr, Inhabited

def Space.text : Space → String
  | .global => "global"
  | .global_cs => "global.cs"
  | .shared => "shared"

def Space.parse (s : String) : Option Space :=
  [.global, .global_cs, .shared].find? fun v => v.text == s

inductive Round where
  | plain | rn | rzi
  deriving BEq, Repr, Inhabited

def Round.text : Round → String
  | .plain => "plain"
  | .rn => "rn"
  | .rzi => "rzi"

def Round.parse (s : String) : Option Round :=
  [.plain, .rn, .rzi].find? fun v => v.text == s

inductive Scratch where
  | p0 | p1 | h0 | h1 | t0 | t1 | t2 | t3 | st0 | st1 | a0 | a1 | t64 | st64 | st64_b | ft0 | ft1 | ft2 | ft3
  deriving DecidableEq, Repr, Inhabited

def Scratch.text : Scratch → String
  | .p0 => "_p0"
  | .p1 => "_p1"
  | .h0 => "_h0"
  | .h1 => "_h1"
  | .t0 => "_t0"
  | .t1 => "_t1"
  | .t2 => "_t2"
  | .t3 => "_t3"
  | .st0 => "_st0"
  | .st1 => "_st1"
  | .a0 => "_a0"
  | .a1 => "_a1"
  | .t64 => "_t64"
  | .st64 => "_st64"
  | .st64_b => "_st64_b"
  | .ft0 => "_ft0"
  | .ft1 => "_ft1"
  | .ft2 => "_ft2"
  | .ft3 => "_ft3"

def Scratch.parse (s : String) : Option Scratch :=
  [.p0, .p1, .h0, .h1, .t0, .t1, .t2, .t3, .st0, .st1, .a0, .a1, .t64, .st64, .st64_b, .ft0, .ft1, .ft2, .ft3].find? fun v => v.text == s

inductive PtxReg where
  | r (idx : Nat)
  | ptr (idx : Nat)
  | len (idx : Nat)
  | v (idx lane : Nat)
  | tmp (s : Scratch)
  deriving DecidableEq, Repr, Inhabited

def PtxReg.text : PtxReg → String
  | .r i => s!"%r{i}"
  | .ptr i => s!"%p{i}"
  | .len i => s!"%l{i}"
  | .v i j => s!"%v{i}_{j}"
  | .tmp s => "%" ++ s.text

def PtxReg.parse (s : String) : Option PtxReg := do
  let n := (s.drop 2).toString
  if s.startsWith "%r" then return .r (← n.toNat?)
  if s.startsWith "%p" then return .ptr (← n.toNat?)
  if s.startsWith "%l" then return .len (← n.toNat?)
  if s.startsWith "%v" then
    let [i,j] := n.splitOn "_" | none
    return .v (← i.toNat?) (← j.toNat?)
  return .tmp (← Scratch.parse (s.drop 1).toString)

inductive PtxPred where
  | positive (reg : PtxReg)
  | negative (reg : PtxReg)
  deriving BEq, Repr

def PtxPred.text : PtxPred → String
  | .positive r => "@" ++ r.text
  | .negative r => "@!" ++ r.text

inductive Arg where
  | reg (r : PtxReg)
  | imm (n : Nat)
  | floatBits (hex : String)
  | special (s : Special)
  | symbol (s : String)
  deriving BEq, Repr

def Arg.text : Arg → String
  | .reg r => r.text
  | .imm n => toString n
  | .floatBits h => "0f" ++ h
  | .special s => "%" ++ s.text
  | .symbol s => s

def ident (s : String) : Bool :=
  !s.isEmpty && !s.front.isDigit && s.toList.all fun c => c.isAlphanum || c == '_'

def Arg.parse (s : String) : Option Arg := do
  if let some n := s.toNat? then return .imm n
  if s.startsWith "0f" then
    let h := (s.drop 2).toString
    guard (h.length == 8 && h.toList.all fun c => c.isDigit || ('A' ≤ c && c ≤ 'F'))
    return .floatBits h
  if let some r := PtxReg.parse s then return .reg r
  if let some sp := Special.parse (s.drop 1).toString then return .special sp
  guard (ident s)
  return .symbol s

inductive Warp where
  | down | up | bfly | idx | all | any | ballot
  deriving BEq, Repr

def Warp.text : Warp → String
  | .down => "shfl.sync.down.b32"
  | .up => "shfl.sync.up.b32"
  | .bfly => "shfl.sync.bfly.b32"
  | .idx => "shfl.sync.idx.b32"
  | .all => "vote.sync.all.pred"
  | .any => "vote.sync.any.pred"
  | .ballot => "vote.sync.ballot.b32"

def Warp.arity : Warp → Nat
  | .down | .up | .bfly | .idx => 3
  | .all | .any | .ballot => 1

def Warp.parse (s : String) : Option Warp :=
  [.down,.up,.bfly,.idx,.all,.any,.ballot].find? fun op => op.text == s

/-- Global 32-bit read-modify-write operations. Each has exactly one spelling,
    so a register-typed variant can never be decoded as another one. -/
inductive Atom where
  | add | min | max | or | cas
  deriving DecidableEq, Repr

def Atom.text : Atom → String
  | .add => "atom.global.add.u32"
  | .min => "atom.global.min.u32"
  | .max => "atom.global.max.u32"
  | .or => "atom.global.or.b32"
  | .cas => "atom.global.cas.b32"

/-- Operands after the address. cas takes the comparand, then the new value. -/
def Atom.arity : Atom → Nat
  | .cas => 2
  | _ => 1

def Atom.parse (s : String) : Option Atom :=
  [.add,.min,.max,.or,.cas].find? fun op => op.text == s

/-- INT8 tensor core products of 16x8 matrices with 16 or 32 inner elements.
    Both factors have the same signedness and the accumulator wraps. -/
inductive Mma where
  | k16_s8 | k16_u8 | k32_s8 | k32_u8
  deriving DecidableEq, Repr

def Mma.text : Mma → String
  | .k16_s8 => "mma.sync.aligned.m16n8k16.row.col.s32.s8.s8.s32"
  | .k16_u8 => "mma.sync.aligned.m16n8k16.row.col.s32.u8.u8.s32"
  | .k32_s8 => "mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32"
  | .k32_u8 => "mma.sync.aligned.m16n8k32.row.col.s32.u8.u8.s32"

/-- Words of each factor held by one lane, for A and then B. -/
def Mma.words : Mma → Nat × Nat
  | .k16_s8 | .k16_u8 => (2,1)
  | .k32_s8 | .k32_u8 => (4,2)

def Mma.parse (s : String) : Option Mma :=
  [.k16_s8,.k16_u8,.k32_s8,.k32_u8].find? fun op => op.text == s

def Op.arity : Op → Nat
  | .mov | .neg | .notOp | .rsqrt_approx | .rcp_approx | .ex2_approx | .sqrt_rn
  | .sin_approx | .cos_approx | .lg2_approx | .sqrt_approx | .absOp | .sqrt_ftz | .neg_ftz | .abs_ftz | .clz | .popc | .brev => 1
  | .addOp | .subOp | .mulOp | .mul_lo | .mul_wide | .divOp | .rem | .minOp | .maxOp
  | .andOp | .orOp | .xorOp | .shl | .shr | .div_rn | .add_rn | .sub_rn | .mul_rn
  | .add_ftz | .sub_ftz | .mul_ftz | .div_ftz | .min_ftz | .max_ftz => 2
  | .mad_lo | .selp | .fma_rn | .fma_ftz | .dp4a_s | .dp4a_u => 3

inductive PtxInsn where
  | label (name : String)
  | bra (pred : Option PtxPred) (target : String)
  | param (ty : PtxType) (dst : PtxReg) (name : String)
  | alu (op : Op) (ty : PtxType) (dst : PtxReg) (args : List Arg)
  | cvt (mode : Round) (dstTy srcTy : PtxType) (dst : PtxReg) (src : Arg)
  | setp (cmp : Cmp) (ty : PtxType) (dst : PtxReg) (lhs rhs : Arg)
  | unpack (lo hi : PtxReg) (src : Arg)
  | warp (op : Warp) (dst : PtxReg) (args : List Arg)
  | mem (write : Bool) (space : Space) (ty : PtxType) (addr : PtxReg) (regs : List PtxReg)
  | atom (op : Atom) (dst addr : PtxReg) (args : List Arg)
  | mma (op : Mma) (d a b c : List PtxReg)
  /-- Four 8x8 matrices of 16-bit elements. Every lane supplies the address of
      one 16-byte row, and receives words read through other lanes' rows. -/
  | ldmatrix (ds : List PtxReg) (addr : PtxReg)
  | barrier
  | ret
  | trap (pred : Option PtxPred)
  deriving BEq, Repr, Inhabited

structure PtxModule where
  name : String
  align16 : List String
  params : List (PtxType × String)
  threads : Nat
  regs : List (PtxType × List PtxReg)
  shared : List (String × Nat)
  code : Array PtxInsn
  deriving BEq, Repr

def regList (rs : List PtxReg) := String.intercalate ", " (rs.map PtxReg.text)
def braced (rs : List PtxReg) := "{" ++ regList rs ++ "}"
def ldmatrixText := "ldmatrix.sync.aligned.m8n8.x4.shared.b16"
def guardText (p : Option PtxPred) := (p.map (·.text ++ " ")).getD ""

def PtxInsn.render : PtxInsn → String
  | .label s => s ++ ":"
  | .bra p l => s!"    {guardText p}bra {l};"
  | .param t d s => s!"    ld.param.{t.text} {d.text}, [{s}];"
  | .alu op t d args =>
    s!"    {op.text}.{t.text} {d.text}, " ++ String.intercalate ", " (args.map Arg.text) ++ ";"
  | .cvt mode dt st d a =>
    let rounding := if mode == .plain then "" else mode.text ++ "."
    s!"    cvt.{rounding}{dt.text}.{st.text} {d.text}, {a.text};"
  | .setp c t d a b => s!"    setp.{c.text}.{t.text} {d.text}, {a.text}, {b.text};"
  | .unpack lo hi a => "    mov.b32 {" ++ regList [lo,hi] ++ "}, " ++ a.text ++ ";"
  | .warp op d args =>
    s!"    {op.text} {d.text}, " ++ String.intercalate ", " (args.map Arg.text) ++ ", 0xffffffff;"
  | .mem w space t addr rs =>
    let values := if rs.length == 1 then regList rs else "{" ++ regList rs ++ "}"
    let address := "[" ++ addr.text ++ "]"
    let operands := if w then address ++ ", " ++ values else values ++ ", " ++ address
    "    " ++ (if w then "st." else "ld.") ++ space.text ++ "." ++ t.text ++ " " ++ operands ++ ";"
  | .atom op d addr args =>
    s!"    {op.text} {d.text}, [{addr.text}], " ++ String.intercalate ", " (args.map Arg.text) ++ ";"
  | .mma op d a b c =>
    "    " ++ op.text ++ " " ++ String.intercalate ", " ([d,a,b,c].map braced) ++ ";"
  | .ldmatrix ds addr => "    " ++ ldmatrixText ++ " " ++ braced ds ++ ", [" ++ addr.text ++ "];"
  | .barrier => "    bar.sync 0;"
  | .ret => "    ret;"
  | .trap p => "    " ++ guardText p ++ "trap;"

def header := "// Generated by Mallow (PTX 8.5, sm_80)\n.version 8.5\n.target sm_80\n.address_size 64\n\n"

def renderPtx (m : PtxModule) : String := Id.run do
  let mut s := header
  if !m.align16.isEmpty then s := s ++ "// requires_align16: " ++ String.intercalate " " m.align16 ++ "\n"
  s := s ++ ".visible .entry " ++ m.name ++ "("
  if !m.params.isEmpty then
    s := s ++ "\n" ++ String.intercalate ",\n" (m.params.map fun (t,n) => s!"    .param .{t.text} {n}") ++ "\n"
  s := s ++ s!")\n.reqntid {m.threads}, 1, 1\n" ++ "{\n"
  for (t,rs) in m.regs do s := s ++ s!"    .reg .{t.text} {regList rs};\n"
  for (n,b) in m.shared do s := s ++ s!"    .shared .align 16 .b8 {n}[{b}];\n"
  s := s ++ "\n"
  for i in m.code do s := s ++ i.render ++ "\n"
  return s ++ "}\n\n"

private def parseLabel (s : String) : Option String := do
  guard (s.startsWith "$L_" && ident (s.drop 1).toString)
  return s

private def stripPair (s : String) := ((s.drop 1).dropEnd 1).toString

def decodeInsn (line : String) : Option PtxInsn := do
  if line.endsWith ":" then return .label (← parseLabel (line.dropEnd 1).toString)
  let mut s := (line.trimAscii.dropEnd 1).toString
  let mut p := none
  if s.startsWith "@" then
    let tag := (s.takeWhile (· != ' ')).toString
    let neg := tag.startsWith "@!"
    let r ← PtxReg.parse (tag.drop (if neg then 2 else 1)).toString
    p := some (if neg then PtxPred.negative r else .positive r)
    s := (s.drop (tag.length + 1)).toString
  if s == "trap" then return .trap p
  if s.startsWith "bra " then return .bra p (← parseLabel (s.drop 4).toString)
  guard p.isNone
  if s == "ret" then return .ret
  if s == "bar.sync 0" then return .barrier
  let mn := (s.takeWhile (· != ' ')).toString
  let operands := (s.drop (mn.length + 1)).toString
  let args := operands.splitOn ", "
  if mn.startsWith "ld.param." then
    let [dst,a] := args | none
    guard (ident (stripPair a))
    return .param (← PtxType.parse (mn.drop 9).toString) (← PtxReg.parse dst) (stripPair a)
  if mn.startsWith "ld." || mn.startsWith "st." then
    let w := mn.startsWith "st."
    let rest := (mn.drop 3).toString
    let sp ← [Space.global_cs, .global, .shared].find? fun v => rest.startsWith (v.text ++ ".")
    let t ← PtxType.parse (rest.drop (sp.text.length + 1)).toString
    let a :: rs := (if w then args else args.reverse) | none
    let rs := if w then rs else rs.reverse
    let vals := String.intercalate ", " rs
    let vals := if vals.startsWith "{" then stripPair vals else vals
    return .mem w sp t (← PtxReg.parse (stripPair a)) (← (vals.splitOn ", ").mapM PtxReg.parse)
  if mn == "mov.b32" && operands.startsWith "{" then
    let [lo,hi,a] := args | none
    return .unpack (← PtxReg.parse (lo.drop 1).toString) (← PtxReg.parse (hi.dropEnd 1).toString) (← Arg.parse a)
  if let some op := Mma.parse mn then
    let [d,a,b,c] ← ((stripPair operands).splitOn "}, {").mapM fun s => (s.splitOn ", ").mapM PtxReg.parse
      | none
    return .mma op d a b c
  if mn == ldmatrixText then
    let [ds,a] := (operands.drop 1).toString.splitOn "}, " | none
    return .ldmatrix (← (ds.splitOn ", ").mapM PtxReg.parse) (← PtxReg.parse (stripPair a))
  let dst :: src := args | none
  let d ← PtxReg.parse dst
  if let some warp := Warp.parse mn then
    guard (src.length == warp.arity + 1 && src.getLast? == some "0xffffffff")
    return .warp warp d (← src.dropLast.mapM Arg.parse)
  if let some atom := Atom.parse mn then
    let addr :: src := src | none
    guard (src.length == atom.arity)
    return .atom atom d (← PtxReg.parse (stripPair addr)) (← src.mapM Arg.parse)
  let ts :: op := (mn.splitOn ".").reverse | none
  let t ← PtxType.parse ts
  if mn.startsWith "cvt." then
    let ds :: mode := op | none
    let [a] := src | none
    let r ← if mode == ["cvt"] then some Round.plain else Round.parse (← mode.head?)
    return .cvt r (← PtxType.parse ds) t d (← Arg.parse a)
  if mn.startsWith "setp." then
    let [a,b] := src | none
    return .setp (← Cmp.parse (← op.head?)) t d (← Arg.parse a) (← Arg.parse b)
  let operation ← Op.parse (String.intercalate "." op.reverse)
  match operation with
  | .dp4a_s | .dp4a_u => guard (t == .s32)
  | .add_rn | .sub_rn | .mul_rn
  | .add_ftz | .sub_ftz | .mul_ftz | .div_ftz | .fma_ftz | .sqrt_ftz | .min_ftz | .max_ftz | .neg_ftz | .abs_ftz => guard (t == .f32)
  | _ => pure ()
  guard (src.length == operation.arity)
  return .alu operation t d (← src.mapM Arg.parse)

private def decodeBody (text : String) : Option PtxModule := do
  let mut lines := ((text.drop header.length).toString.splitOn "\n")
  let mut align16 := []
  if (← lines.head?).startsWith "// requires_align16: " then
    align16 := ((← lines.head?).drop 21).toString.splitOn " "
    guard (align16.all ident)
    lines := lines.drop 1
  let entry ← lines.head?
  let name := ((entry.drop 16).takeWhile (· != '(')).toString
  guard (ident name)
  let mut params := []
  let mut threads := 0
  let mut regs := []
  let mut shared := []
  let mut code := #[]
  for line in lines.drop 1 do
    if line.startsWith "    .param ." then
      let [t,n] := ((line.drop 12).toString.replace "," "").splitOn " " | none
      guard (ident n)
      params := (← PtxType.parse t, n) :: params
    else if line.startsWith ".reqntid " then
      threads ← ((line.drop 9).takeWhile Char.isDigit).toString.toNat?
    else if line.startsWith "    .reg ." then
      let body := ((line.drop 10).dropEnd 1).toString
      let t := (body.takeWhile (· != ' ')).toString
      let rs ← ((body.drop (t.length + 1)).toString.splitOn ", ").mapM PtxReg.parse
      regs := (← PtxType.parse t, rs) :: regs
    else if line.startsWith "    .shared " then
      let [n,b] := ((line.drop 26).dropEnd 2).toString.splitOn "[" | none
      guard (ident n)
      shared := (n, ← b.toNat?) :: shared
    else if !["",")","{","}"].contains line then
      code := code.push (← decodeInsn line)
  return ⟨name, align16, params.reverse, threads, regs.reverse, shared.reverse, code⟩

def decodePtx (text : String) : Option PtxModule := do
  let m ← decodeBody text
  guard (renderPtx m == text)
  return m

theorem decode_exact {text : String} {m : PtxModule} (h : decodePtx text = some m) :
    renderPtx m = text := by
  simp [decodePtx, guard, Option.bind_eq_some_iff] at h
  grind

end MallowCert.Ptx
