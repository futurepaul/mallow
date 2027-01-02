import Lean
import MallowCert.WasmFfi
import MallowCert.Wasm.EncodeSound

namespace MallowCert.Wasm

#print axioms wasm_const_time_noninterference
#print axioms wasm_hermetic_policy_sound
#print axioms wasm_encode_eq_imp_step_eq
#print axioms wasm_checked_step_eq
#print axioms wasm_requires_violated_traps
#print axioms wasm_bounded_export_terminates
#print axioms wasm_bounded_calls_acyclic

private def scalar (args : List WasmValType) (ret : WasmValType) : Contract :=
  { sig := ⟨args, some ret⟩ }

private def simple (name : String) (c : Contract) : WasmPolicy :=
  { funcs := [c], exports := [(name,0)] }

private def readBytes : Grant := ⟨.slice 0 1 1, false⟩

private def findPolicy := simple "find_byte"
  { scalar [.i32,.i32,.i32,.i32] .i64 with grants := [readBytes] }

private def paethPolicy : WasmPolicy :=
  let sig := scalar [.i32,.i32,.i32] .i32
  { funcs := [sig,sig], exports := [("paeth",0)] }

private def testPolicy : WasmPolicy :=
  { funcs := [
      { scalar [.i32,.i32] .i64 with grants := [readBytes] },
      { scalar [.i32,.i32,.i64] .i32 with grants := [readBytes] },
      scalar [.i32,.i32] .i32, scalar [.i32,.i32,.i32] .i32, scalar [.f32,.f32] .f32,
      scalar [.i32,.i32] .i32, scalar [.i64,.i64] .i64,
      { scalar [.i32] .i32 with frame := 16, grants := [⟨.frame 16,true⟩] },
      { scalar [.i32] .i32 with grants := [⟨.static 1024 4,false⟩] },
      { scalar [.i32,.i32,.i32,.i32] .i32 with grants := [⟨.slice 0 1 8,false⟩,⟨.slice 2 3 4,true⟩] },
      scalar [.f32] .i32, scalar [.f32] .i64, scalar [.i32] .i32]
    exports := [("sum_window",0), ("read_word",1), ("scalar",2), ("choose",3), ("fp_math",4),
      ("quotient",5), ("remainder",6), ("frame",7), ("lookup",8), ("copy_word",9),
      ("truncate32",10), ("truncate64",11), ("call_scalar",12)]
    segments := [⟨1024,[11,22,33,44]⟩] }

private def simdPolicy := simple "twice"
  { sig := ⟨[.i32,.i32], none⟩, grants := [⟨.slice 0 1 16,true⟩] }

private def sample (code : List WasmInsn) : WasmModule :=
  ⟨16, [⟨⟨[],some .i32⟩, [.i32,.i32,.i32,.i64,.f32,.i64,.f64,.i64,.i64], code ++ [.end]⟩], [("sample",0)], [], []⟩

private def privateArg (code : List WasmInsn) : Bool :=
  let c := scalar [.i32] .i32
  let p := { simple "sample" c with protection := [{secret := [0]}], hermetic := true }
  let m := sample code
  let m := {m with funcs := m.funcs.map fun f => {f with sig := c.sig}}
  checkWasmObject p m (encode m)

#guard privateArg [.get 0,.iconst .w32 1,.bin .w32 .xor]
#guard privateArg [.get 0,.iconst .w32 1,.get 0,.select]
#guard !privateArg [.get 0,.ifThen,.end,.get 0]
#guard !privateArg [.block,.block,.get 0,.brTable [0] 1,.end,.iconst .w32 1,.ret,.end,.iconst .w32 2]
#guard Ct.check [.block,.block,.get 1,.brTable [0] 1,.end,.iconst .w32 1,.ret,.end,.iconst .w32 2,.end] ⟨[0]⟩
#guard !Ct.check [.block,.block,.get 0,.brTable [0] 1,.end,.iconst .w32 1,.ret,.end,.iconst .w32 2,.end] ⟨[0]⟩
#guard encodeInsn 0 (.brTable [0,1] 2) == [0x0e,2,0,1,2]
#guard !privateArg [.get 0,.divConst .w32 .divU 3]
#guard !privateArg [.get 0,.call 0]
#guard Ct.check [.get 1,.ifThen,.get 0,.drop,.end,.end] ⟨[0]⟩
#guard Ct.check [.loop,.get 1,.brIf 0,.end,.end] ⟨[0]⟩
#guard !Ct.check [.loop,.get 0,.brIf 0,.end,.end] ⟨[0]⟩
#guard !Ct.check [.loop,.get 1,.brIf 0,.get 0,.set 1,.br 0,.end,.end] ⟨[0]⟩
#guard !Ct.check [.get 0,.mem .load8U 0 none,.end] ⟨[0]⟩
#guard !Ct.check [.get 0,.get 0,.mem .store8 0 none,.end] ⟨[0]⟩
#guard checkHermetic testPolicy (sample [])
#guard !checkHermetic testPolicy (sample [.call 1])
#guard !checkHermetic {testPolicy with funcs := [{scalar [] .i32 with
    grants := [⟨.static 0 8,true⟩]}]} (sample [])

private def sampleOK (code : List WasmInsn) :=
  let p := simple "sample" (scalar [] .i32)
  let m := sample code
  checkWasmObject p m (encode m)

/-- Exercise the same executable steps used by the whole-execution theorem. -/
private def sampleRun (code : List WasmInsn) : Exec (Option WasmMachine) := do
  let m := sample code
  unless sampleOK code do throw .malformed
  run m (← start m (initialMemory m) "sample" []) 100

#guard (sampleRun [.block, .loop, .iconst .w32 0, .brIf 0, .br 1, .end, .end,
    .iconst .w32 0, .ifThen, .unreachable, .otherwise, .iconst .w32 42, .ret,
    .end, .unreachable] matches .ok (some { stack := [⟨.i32,42⟩], calls := [], done := true, .. }))
#guard (sampleRun [.loop, .br 0, .end, .iconst .w32 0] matches .ok none)
#guard (sampleRun [.iconst .w32 0, .ifThen, .unreachable, .end, .iconst .w32 1]
    matches .ok (some { stack := [⟨.i32,1⟩], .. }))
#guard (sampleRun [.iconst .w32 1, .iconst .w32 0, .quot .w32 .remU true] matches .error .explicit)
#guard (sampleRun [.iconst .w32 (-2147483648), .iconst .w32 (-1), .quot .w32 .divS true]
    matches .error .explicit)
#guard (sampleRun [.block,.block,.block,.iconst .w32 1,.brTable [0,1] 2,
    .end,.iconst .w32 10,.ret,.end,.iconst .w32 20,.ret,.end,.iconst .w32 30,.ret]
    matches .ok (some { stack := [⟨.i32,20⟩], calls := [], done := true, .. }))
#guard (sampleRun [.block,.block,.block,.iconst .w32 99,.brTable [0,1] 2,
    .end,.iconst .w32 10,.ret,.end,.iconst .w32 20,.ret,.end,.iconst .w32 30,.ret]
    matches .ok (some { stack := [⟨.i32,30⟩], calls := [], done := true, .. }))
#guard !sampleOK [.block,.iconst .w32 0,.brTable [0,2] 0,.end,.iconst .w32 1]

#guard sampleOK [.iconst .w32 10, .divConst .w32 .divU 2]
#guard !sampleOK [.iconst .w32 10, .divConst .w32 .divU 0]
#guard !sampleOK [.iconst .w32 (-2147483648), .divConst .w32 .divS (-1)]
#guard sampleOK [.iconst .w32 (-2147483648), .divConst .w32 .remS (-1)]
#guard !sampleOK [.iconst .w32 1, .iconst .w32 0, .quot .w32 .divU false]
#guard !sampleOK [.iconst .w32 0, .mem .load32 4294967295 none]
#guard !sampleOK [.iconst .w64 0]
#guard !sampleOK [.bin .w32 .add]
#guard sampleOK [.iconst .w32 40, .unary (.count .w32 .clz), .unary (.count .w32 .ctz), .unary (.count .w32 .popcnt)]
#guard sampleOK [.iconst .w64 40, .unary (.count .w64 .popcnt), .unary .wrap]
#guard !sampleOK [.iconst .w64 40, .unary (.count .w32 .popcnt)]
#guard !sampleOK [.iconst .w32 40, .unary (.count .w64 .clz), .unary .wrap]
#guard !sampleOK [.unary (.count .w32 .ctz)]
#guard sampleOK [.iconst .w32 1, .iconst .w32 31, .bin .w32 .rotl]
#guard !sampleOK [.iconst .w32 1, .iconst .w64 31, .bin .w32 .rotl]
#guard [Word.w32, .w64].flatMap (fun w => [BitCount.clz, .ctz, .popcnt].map fun op =>
    encodeInsn 0 (.unary (.count w op))) == [[0x67],[0x68],[0x69],[0x79],[0x7a],[0x7b]]
#guard [Word.w32, .w64].map (fun w => encodeInsn 0 (.bin w .rotl)) == [[0x77],[0x89]]
#guard (alu .w32 .rotl 0x80000001 0).bits == 0x80000001
#guard (alu .w64 .rotl 0x8000000000000001 65).bits == 3
#guard reverseBytes 0x0102030405060708 8 == 0x0807060504030201
#guard !sampleOK [.loop, .br 1, .end, .iconst .w32 0]
#guard !checkAccess { scalar [.i32,.i32] .i32 with grants := [readBytes] } .store8 0 (some (readBytes.region,1))
#guard !checkAccess { scalar [.i32,.i32] .i32 with grants := [readBytes] } .load32 0 (some (readBytes.region,1))
#guard !checkAccess { scalar [.i32,.i32] .i32 with grants := [readBytes] } .load32 1 (some (readBytes.region,4))
#guard (readU.run [0x80,0]).isNone
#guard (readU.run [255,255,255,255,16]).isNone
#guard ((readS .w32).run [0xff,0x7f]).isNone
#guard ((readS .w64).run (sleb (-9223372036854775808))) == some (-9223372036854775808,[])

private def readHandle := { scalar [.i32,.i32] .i32 with grants := [readBytes] }
private def writeHandle := { readHandle with grants := [⟨readBytes.region,true⟩] }

#guard callOK writeHandle readHandle [some 1,some 0]
#guard !callOK readHandle writeHandle [some 1,some 0]
#guard !callOK readHandle readHandle [some 0,some 1]
#guard !callOK readHandle readHandle [none,some 0]
#guard !callOK readHandle { readHandle with grants := [⟨.slice 0 1 2,false⟩] } [some 1,some 0]
#guard !callOK writeHandle
  { scalar [.i32,.i32,.i32,.i32] .i32 with grants := [⟨.slice 0 1 1,true⟩,⟨.slice 2 3 1,true⟩] }
  [some 1,some 0,some 1,some 0]

#guard callOK readHandle
  { scalar [.i32,.i32,.i32,.i32] .i32 with grants := [readBytes,⟨.slice 2 3 1,false⟩] }
  [some 1,some 0,some 1,some 0]
#guard !validViews 10 0 6 5 10
#guard !validViews 10 0 4 5 11
#guard validViews 10 4 10 0 4
#guard !checkAccess { readHandle with grants := [⟨.slice 0 1 8,false⟩] }
  .loadD 0 (some (.slice 0 1 8,4))

private def certWire (m : WasmModule) : ByteArray :=
  ⟨([0x4d,0x57,0x43,1] ++ encodeBodies m.funcs).toArray⟩

-- An otherwise valid sample ABI, with no memory authority.
private def sampleWire : ByteArray :=
  ⟨([0x4d,0x57,0x50,1,16] ++ uleb 65536 ++ [1,0x60,0,1,0x7f,0,0,1,6] ++
    "sample".toUTF8.toList ++ [0,0]).toArray⟩

private def sampleStatus (code : List WasmInsn) :=
  let m := sample code
  checkWasmObjectStatus sampleWire (certWire m) (encode m)

#guard sampleStatus [.iconst .w32 42] == 0
#guard checkWasmObjectStatus sampleWire (certWire (sample [.iconst .w32 42]))
  (encode (sample [.iconst .w32 43])) == 1
#guard sampleStatus [.iconst .w32 0, .mem .load32 4294967295 none] == 1
#guard sampleStatus [.iconst .w32 1, .iconst .w32 0, .quot .w32 .divU false] == 1
#guard (decodeWasmPolicy ⟨#[0x4d,0x57,0x50,1,0x90,0,0,0,0,0]⟩).isNone

/- Repin both the module and the certificate on every mutation. In
   particular a missing debit remains a valid ordinary Wasm loop. -/
private def scratchTypes : List WasmValType := [.i32,.i32,.i32,.i64,.f32,.i64,.f64,.i64,.i64]

private def protectedWire (contract row : Bytes) : ByteArray :=
  ⟨([0x4d,0x57,0x50,2,16] ++ uleb 65536 ++ [1,0x60] ++ contract ++
      [1,1,120,0,0] ++ row).toArray⟩

private def fuelWire := protectedWire [1,0x7e,1,0x7e,0,0] [1,0]
private def fuelSig : Signature := ⟨[.i64],some .i64⟩
private def debit := fuelHeader 1 fuelSig 0
private def meteredSample (header : List WasmInsn) : WasmModule :=
  let code := [.get 0,.set 1,.loop] ++ header ++ [.br 0,.end,.iconst .w64 9,.end]
  ⟨16,[⟨fuelSig,.i64 :: scratchTypes,code⟩],[("x",0)],[],[]⟩

private def meterStatus (header : List WasmInsn) :=
  let m := meteredSample header
  checkWasmObjectStatus fuelWire (certWire m) (encode m)

#guard meterStatus debit == 0
#guard meterStatus [] == 1
#guard meterStatus (debit.take 6) == 1
#guard meterStatus (debit.map (fun i => if i == .bin .w64 .sub then .bin .w64 .add else i)) == 1
#guard meterStatus (debit ++ [.get 0,.set 1]) == 1
#guard meterStatus (debit ++ [.get 0,.set 0]) == 1
#guard meterStatus (debit ++ [.get 0,.tee 1,.drop]) == 1
#guard meterStatus (debit ++ [.get 0,.call 0,.drop]) == 1
#guard meterStatus (debit ++ [.loop,.end]) == 1
#guard (decodeWasmPolicy (protectedWire [1,0x7e,1,0x7e,0,0] [2,0])).isNone

private def fuelRun (fuel : Nat) : Exec (Option WasmMachine) := do
  let m := meteredSample debit
  let s ← start m (initialMemory m) "x" [word .w64 fuel]
  run m s ((s.f.code.length+10)*(fuel+1))

#guard (fuelRun 0 matches .ok (some { stack := [⟨.i64,0⟩], done := true, .. }))
#guard (fuelRun 5 matches .ok (some { stack := [⟨.i64,0⟩], done := true, .. }))

-- Repin the complete three-body certificate, including mutations of the
-- deepest helper. Index 0 calls either 2 directly or 1 which calls 2.
private def callsWire : ByteArray :=
  let contract : Bytes := [0x60,1,0x7e,1,0x7e,0,0]
  ⟨([0x4d,0x57,0x50,2,16] ++ uleb 65536 ++ [3] ++ contract ++ contract ++ contract ++
    [1,1,120,0,0,1,0,0,0,0,0]).toArray⟩

private def callsSample (target : Nat) (body : List WasmInsn) : WasmModule :=
  ⟨16,[⟨fuelSig,.i64 :: scratchTypes,[.get 0,.set 1,.get 0,.call target,.end]⟩,
    ⟨fuelSig,scratchTypes,[.get 0,.call 2,.end]⟩,
    ⟨fuelSig,scratchTypes,body⟩],[("x",0)],[],[]⟩

private def callsStatus (body : List WasmInsn) (target := 1) :=
  let m := callsSample target body
  checkWasmObjectStatus callsWire (certWire m) (encode m)

private def increment : List WasmInsn := [.get 0,.iconst .w64 1,.bin .w64 .add,.end]

private def callsRun (target : Nat) : Exec (Option WasmMachine) := do
  let m := callsSample target increment
  let s ← start m (initialMemory m) "x" [word .w64 5]
  run m s (Fuel.passCost m s.f * (5+1))

#guard callsStatus increment 2 == 0
#guard callsStatus increment == 0
#guard (callsRun 2 matches .ok (some { stack := [⟨.i64,6⟩], calls := [], done := true, .. }))
#guard (callsRun 1 matches .ok (some { stack := [⟨.i64,6⟩], calls := [], done := true, .. }))
#guard callsStatus ([.loop,.br 0,.end] ++ increment) == 1
#guard callsStatus [.get 0,.call 1,.end] == 1
#guard callsStatus [.get 0,.call 2,.end] == 1
#guard callsStatus [.get 0,.call 3,.end] == 1
#guard callsStatus [.unreachable,.end] == 1
#guard callsStatus [.get 0,.get 0,.quot .w64 .divU true,.end] == 1
#guard meterStatus (debit ++ [.block,.block,.iconst .w32 0,.brTable [0] 1,.end,.br 0,.end]) == 0
#guard callsStatus [.block,.block,.get 0,.unary .wrap,.brTable [0] 1,.end,.iconst .w64 10,.ret,.end,.iconst .w64 20,.end] == 0

-- Even an unrelated cycle is forbidden. An unrelated loop is harmless.
private def unusedStatus (body : List WasmInsn) :=
  let m := callsSample 2 increment
  let m := {m with funcs := m.funcs.set 1 ⟨fuelSig,scratchTypes,body⟩}
  checkWasmObjectStatus callsWire (certWire m) (encode m)

#guard unusedStatus [.get 0,.call 1,.end] == 1
#guard unusedStatus ([.loop,.br 0,.end] ++ increment) == 0

-- Insert a real function import ("m"."g", type 0) after the type section.
-- The canonical object format only permits defined functions.
#guard (let m := callsSample 1 increment
        let bs := (encode m).toList
        let offset := 10 + (bs[9]?.getD 0).toNat
        let imported := bs.take offset ++ [2,7,1,1,109,1,103,0,0] ++ bs.drop offset
        let guest := callsWire.set! 3 (PolicyWire.wasmProtectedVersion ||| PolicyWire.wasmHermetic)
        checkWasmObjectStatus guest (certWire m) (encode m) == 0 &&
        checkWasmObjectStatus guest (certWire m) ⟨imported.toArray⟩ == 1 &&
        checkWasmObjectStatus callsWire (certWire m) ⟨imported.toArray⟩ == 1)

private def sharedWire (row : Bytes) :=
  protectedWire [2,0x7f,0x7f,1,0x7f,0,1,0,0,0,1] row

private def sharedSample : WasmModule :=
  let load := WasmInsn.mem .load8U 0 (some (.slice 0 1 1,1))
  ⟨16,[⟨readHandle.sig,scratchTypes,[.get 0,load,.get 0,load,.bin .w32 .add,.end]⟩],[("x",0)],[],[]⟩

-- Cyclic return_call_indirect: unmetered safety, metered cyclic termination, and CT rejection.
private def tailSig : Signature := ⟨[.i64, .i64], some .i64⟩
private def tailContract : Contract := { sig := tailSig }
private def tailPingBody : List WasmInsn := [
  .get 0, .unary (.eqz .w64), .ifThen, .get 1, .ret, .end,
  .get 0, .iconst .w64 1, .bin .w64 .sub,
  .get 1, .iconst .w64 10, .bin .w64 .add,
  .iconst .w32 1, .returnCallIndirect 0, .end]
private def tailPongBody : List WasmInsn := [
  .get 0, .unary (.eqz .w64), .ifThen, .get 1, .ret, .end,
  .get 0, .iconst .w64 1, .bin .w64 .sub,
  .get 1, .iconst .w64 1, .bin .w64 .add,
  .iconst .w32 0, .returnCallIndirect 0, .end]
private def tailMod : WasmModule :=
  ⟨16, [⟨tailSig, scratchTypes, tailPingBody⟩, ⟨tailSig, scratchTypes, tailPongBody⟩],
   [("ping", 0), ("pong", 1)], [], [0, 1]⟩
private def tailPol : WasmPolicy :=
  { funcs := [tailContract, tailContract], exports := [("ping", 0), ("pong", 1)], table := [0, 1] }

#guard checkWasmObject tailPol tailMod (encode tailMod)
#guard !checkWasmObject { tailPol with table := [0, 2] } { tailMod with table := [0, 2] } (encode { tailMod with table := [0, 2] })
#guard !checkTailSlots {tailMod with table := []} ⟨tailSig, scratchTypes, tailPingBody⟩
#guard !checkTailSlots {tailMod with table := [0]} ⟨tailSig, scratchTypes, tailPingBody⟩
#guard !checkTailSlots {tailMod with funcs := [⟨tailSig, scratchTypes, tailPingBody⟩, ⟨fuelSig, [], []⟩]} ⟨tailSig, scratchTypes, tailPingBody⟩
#guard !Ct.check tailPingBody ⟨[0]⟩
#guard (do
  let s ← start tailMod (initialMemory tailMod) "ping" [word .w64 4, word .w64 0]
  run tailMod s 200) matches .ok (some { stack := [⟨.i64, 22⟩], calls := [], done := true, .. })

-- Metered cyclic return_call_indirect: terminates on fuel exhaustion and returns value when fuel suffices.
private def mTailSig : Signature := ⟨[.i64, .i64], some .i64⟩
private def mTailDebit := fuelHeader 4 mTailSig 0
private def mTailPing (deb : List WasmInsn) : List WasmInsn :=
  [.get 0, .set 4,
   .get 1, .iconst .w64 10, .bin .w64 .add, .set 2,
   .iconst .w32 1, .set 3] ++ deb ++
  [.get 4, .get 2, .get 3, .returnCallIndirect 0, .end]
private def mTailPong : List WasmInsn :=
  [.get 0, .set 4,
   .get 1, .iconst .w64 1, .bin .w64 .add, .set 2,
   .iconst .w32 0, .set 3] ++ mTailDebit ++
  [.get 4, .get 2, .get 3, .returnCallIndirect 0, .end]
private def mTailLocals : List WasmValType := [.i64, .i32, .i64] ++ scratchTypes
private def mTailMod (deb : List WasmInsn) : WasmModule :=
  ⟨16, [⟨mTailSig, mTailLocals, mTailPing deb⟩, ⟨mTailSig, mTailLocals, mTailPong⟩],
   [("mping", 0), ("mpong", 1)], [], [0, 1]⟩
private def mTailPol : WasmPolicy :=
  { funcs := [{ sig := mTailSig }, { sig := mTailSig }],
    exports := [("mping", 0), ("mpong", 1)],
    table := [0, 1],
    protection := [{ fuel := some 0 }, { fuel := some 0 }] }

#guard checkWasmObject mTailPol (mTailMod mTailDebit) (encode (mTailMod mTailDebit))
#guard !checkTailSlots (mTailMod mTailDebit)
  ⟨mTailSig, mTailLocals, (mTailPing mTailDebit).map fun i =>
    if i == .iconst .w32 1 then .iconst .w32 2 else i⟩
#guard !checkWasmObject mTailPol (mTailMod []) (encode (mTailMod []))
#guard (do
  let m := mTailMod mTailDebit
  let s ← start m (initialMemory m) "mping" [word .w64 3, word .w64 0]
  run m s (Fuel.passCost m s.f * 4)) matches .ok (some { stack := [⟨.i64, 0⟩], calls := [], done := true, .. })

#guard checkWasmObjectStatus (sharedWire [0,1,0]) (certWire sharedSample) (encode sharedSample true) == 0
#guard checkWasmObjectStatus (sharedWire [0,1,0]) (certWire sharedSample) (encode sharedSample) == 1
#guard (decodeWasmPolicy (sharedWire [0,1])).isNone
#guard (decodeWasmPolicy (sharedWire [0,1,1])).isNone
#guard (decodeWasmPolicy (sharedWire [0,2,0,0])).isNone
#guard (decodeWasmPolicy (sharedWire [0,1,0x80,0])).isNone
#guard (decodeWasmPolicy (sharedWire [1,0])).isNone
#guard (decodeWasmPolicy (sharedWire [0,0])).isNone

private def sharedRun : Exec WasmMachine := do
  let some p := decodeWasmPolicy (sharedWire [0,1,0]) | throw .malformed
  let s ← start sharedSample (initialMemory sharedSample) "x" [word .w32 4096,word .w32 1]
  let a ← steps sharedSample (refresh (p.mode 0) readHandle s s (fun _ => 13)) 2
  let b := refresh (p.mode 0) readHandle s a (fun _ => 29)
  unless b.mem.read 4095 == 0 && b.mem.read 4097 == 0 do throw .bounds
  steps sharedSample b 4

#guard (sharedRun matches .ok { stack := [⟨.i32,42⟩], done := true, .. })

private def checkExecution (m : WasmModule) (name : String) (args : List Value)
    (expected : List Nat) (stored : Option Nat := none) : IO Unit := do
  let mem := (initialMemory m).store 4096 6 0x060504030201
  let result := do
    let s ← start m mem name args
    run m s 10000
  match result with
  | .error t => throw (IO.userError s!"{name}: unexpected trap {repr t}")
  | .ok none => throw (IO.userError s!"{name}: exhausted fuel")
  | .ok (some s) =>
    unless s.stack.map Value.bits == expected && s.mem.sp == mem.sp do
      throw (IO.userError s!"{name}: unexpected result {repr s.stack} or unbalanced frame")
    if let some n := stored then
      unless s.mem.load 4096 16 == n do throw (IO.userError s!"{name}: incorrect vector store")

private def i32 (n : Int) := word .w32 n

private def exerciseMachine (m : WasmModule) : IO Unit := do
  if (m.exports.lookup "find_byte").isSome then
    checkExecution m "find_byte" [i32 4096, i32 6, i32 4, i32 0] [3]
    checkExecution m "find_byte" [i32 4096, i32 6, i32 9, i32 0] [6]
  if (m.exports.lookup "paeth").isSome then
    checkExecution m "paeth" [i32 42, i32 10, i32 10] [42]
  if (m.exports.lookup "sum_window").isSome then
    checkExecution m "sum_window" [i32 4096, i32 6] [21]
    checkExecution m "read_word" [i32 4096, i32 6, word .w64 2] [0x06050403]
    checkExecution m "lookup" [i32 2] [33]
    checkExecution m "call_scalar" [i32 7] [14]
    checkExecution m "truncate32" [fpBits (-12.75)] [(i32 (-12)).bits]
    checkExecution m "truncate64" [fpBits (-0.75)] [0]
    checkExecution m "frame" [i32 147] [147]
    checkExecution m "quotient" [i32 (-13), i32 4] [(i32 (-3)).bits]
    checkExecution m "remainder" [word .w64 123, word .w64 10] [3]
    checkExecution m "fp_math" [fpBits 2.25, fpBits (-2)] [(fpBits (-7.5)).bits]
  if (m.exports.lookup "twice").isSome then
    checkExecution m "twice" [i32 4096, i32 1] [] (some 0x0c0a08060402)

/-- Repin the modified AST to rule out acceptance of a newly supplied,
    self-consistent certificate that omits a guard. -/
private def rejectUnsafe (policy : ByteArray) (p : WasmPolicy) (m : WasmModule) : IO Unit := do
  let strip : WasmInsn → WasmInsn := fun i =>
    if let .mem op off _ := i then .mem op off none
    else if let .quot w op _ := i then .quot w op false
    else i
  for (f,k) in m.funcs.zipIdx do
    let code := f.code.map strip
    if code != f.code then
      let changed := { m with funcs := m.funcs.set k { f with code } }
      let bytes := encode changed
      unless parse p bytes == some changed do throw (IO.userError "unguarded test did not decode")
      unless checkWasmObjectStatus policy (certWire changed) bytes == 1 do
        throw (IO.userError s!"expected safety rejection for unguarded function {k}")

/-- Require a safety rejection after independently re-encoding both the
    certificate and the module. Syntax failures are not negative controls. -/
private def rejectBody (policy : ByteArray) (p : WasmPolicy) (m : WasmModule)
    (k : Nat) (code : List WasmInsn) (reason : String) : IO Unit := do
  let some f := m.funcs[k]? | throw (IO.userError "missing fixture function")
  let changed := { m with funcs := m.funcs.set k { f with code } }
  let bytes := encode changed
  let cert := certWire changed
  unless parse p bytes == some changed && decodeWasmCert p cert == some changed &&
      checkWasmObjectStatus policy cert bytes == 1 &&
      (explainWasmObject policy cert bytes).contains reason do
    throw (IO.userError s!"expected {reason}, got {explainWasmObject policy cert bytes}")

private def lockstepChecks (policy : ByteArray) (p : WasmPolicy) (m : WasmModule) : IO Unit := do
  if let some k := m.exports.lookup "transfer" then
    let some f := m.funcs[k]? | throw (IO.userError "missing transfer")
    let some (.call idx) := f.code.find? (fun i => i matches .call _) |
      throw (IO.userError "missing call")
    -- Swap disjoint grants so the read-only one occupies the writable slot.
    rejectBody policy p m k [.get 2,.get 3,.get 0,.get 1,.call idx,.ret,.end] "call contract"
    -- Duplicate the writable grant, with one copy downgraded to read-only.
    rejectBody policy p m k [.get 2,.get 3,.get 2,.get 3,.call idx,.ret,.end] "call contract"
    checkExecution m "nested" [i32 4096, i32 1] [81]
    checkExecution m "share" [word .w64 1, i32 4096, i32 6] [4]
  if let some k := m.exports.lookup "doubles" then
    -- One past the last element, without the required eight-byte guard.
    rejectBody policy p m k [.get 0,.get 1,.iconst .w32 8,.bin .w32 .mul,
      .bin .w32 .add,.mem .loadD 0 none,.ret,.end] "memory bounds"
    checkExecution m "literal" [] [0x3ff0000000000001]
    checkExecution m "round64" [word .w64 0x7ff0000000000001] [0x7ff0000000000001]
    checkExecution m "f64_i32" [⟨.f64,0x7ff8000000000001⟩] [0]
    checkExecution m "f64_u64" [⟨.f64,0x7ff0000000000000⟩] [2^64-1]
    checkExecution m "f64_ne" [⟨.f64,0x7ff8000000000001⟩,doubleBits 0] [1]
  if let some k := m.exports.lookup "leak1" then
    let some f := m.funcs[k]? | throw (IO.userError "missing leak1")
    let code := f.code.filter (fun i => !(i matches .zeroFrame _))
    rejectBody policy p m k code "frame initialization"
    let short := f.code.map fun i => match i with
      | .zeroFrame n => WasmInsn.zeroFrame (n-1)
      | _ => i
    rejectBody policy p m k short "frame initialization"
    let changed := { m with funcs := m.funcs.set k { f with code := short } }
    let result : Exec (Option WasmMachine) := do
      let s ← start changed (initialMemory changed) "leak1" [i32 63]
      run changed s 1000
    unless result matches .error .uninitialized do
      throw (IO.userError "one missing initialized byte did not trap in the machine")
    checkExecution m "leak1" [i32 63] [0]

/-- The compiled body must contain the literal sequence whose execution is
    proved to reverse the bytes, reading some local of that function. -/
private def requireSwap (m : WasmModule) (name : String) (seqs : Nat → List (List WasmInsn)) : IO Unit := do
  let some f := (m.exports.lookup name).bind (m.funcs[·]?) | throw (IO.userError s!"missing {name}")
  let found := (List.range (f.fp+1)).any fun k => (seqs k).any fun seq => 
    (List.range f.code.length).any fun i => seq.isPrefixOf (f.code.drop i)
  unless found do throw (IO.userError s!"{name}: compiled code is not the proved byte swap")

private def bitChecks (policy : ByteArray) (p : WasmPolicy) (m : WasmModule) : IO Unit := do
  let some k := m.exports.lookup "raw32" | return
  requireSwap m "bswap16" fun k => [swap16 k]
  for name in ["bswap32","be32"] do requireSwap m name fun k => [swap32 k]
  for name in ["bswap64","be64"] do
    requireSwap m name fun k => (List.range 64).map (swap64 k)
  for (w,suffix) in [(Word.w32,"32"),(.w64,"64")] do
    for n in [0,1,2,0x80000000,0x01020304,0xffffffff,0x0102030405060708,2^63,2^64-1] do
      let v := word w n
      let bits := fun op => [(count w op v.bits).bits]
      checkExecution m ("lzcnt" ++ suffix) [v] (bits .clz)
      checkExecution m ("tzcnt" ++ suffix) [v] (bits .ctz)
      checkExecution m ("popcnt" ++ suffix) [v] (bits .popcnt)
      checkExecution m ("bswap" ++ suffix) [v] [reverseBytes v.bits (w.bits/8)]
  checkExecution m "bswap16" [i32 0x1234] [0x3412]
  -- Six bytes 1..6 at 4096, read at odd addresses.
  checkExecution m "le16" [i32 4096, i32 6, word .w64 1] [0x0302]
  checkExecution m "be16" [i32 4096, i32 6, word .w64 3] [0x0405]
  checkExecution m "le32" [i32 4096, i32 6, word .w64 1] [0x05040302]
  checkExecution m "be32" [i32 4096, i32 6, word .w64 1] [0x02030405]
  checkExecution m "le64" [i32 4095, i32 8, word .w64 0] [0x0006050403020100]
  checkExecution m "be64" [i32 4095, i32 8, word .w64 0] [0x0001020304050600]
  let result := do
    let s ← start m (initialMemory m) "raw32" [i32 4096, i32 6, word .w64 3]
    run m s 1000
  unless result matches .error .explicit do throw (IO.userError "out-of-bounds load did not trap at its guard")
  -- The same load without a guard, and with one byte too little checked.
  let load := fun cap => [.get 0,.get 2,.unary .wrap,.bin .w32 .add,.mem .load32 0 cap,.ret,.end]
  rejectBody policy p m k (load none) "memory bounds"
  let narrow := { m with funcs := m.funcs.modify k fun f => { f with code := load (some (.slice 0 1 1,3)) } }
  if certify p.toPolicy narrow then throw (IO.userError "accepted a load wider than its guard")

/-- Calls into other source modules end up as ordinary, fully checked
    functions. Hiding or widening their contracts must not certify. -/
private def linkChecks (policy : ByteArray) (p : WasmPolicy) (m : WasmModule) : IO Unit := do
  let some k := m.exports.lookup "css_keyframes_next" | return
  let some f := m.funcs[k]? | throw (IO.userError "missing css_keyframes_next")
  let some (.call idx) := f.code.find? (· matches .call _) | throw (IO.userError "missing linked call")
  unless idx < m.funcs.length && !m.exports.any (·.2 == idx) do
    throw (IO.userError "expected an internal callee")
  checkExecution m "css_keyframes_next" [i32 1, i32 4096, i32 4096, i32 1] [0]
  checkExecution m "css_keyframes_next" [i32 0, i32 4096, i32 8192, i32 1] [0x0605]
  -- Swap base and length, then pass a computed base instead of the parameter.
  rejectBody policy p m k [.get 0,.get 3,.get 2,.call idx,.ret,.end] "call contract"
  rejectBody policy p m k [.get 0,.get 2,.iconst .w32 4,.bin .w32 .add,.get 3,.call idx,.ret,.end] "call contract"
  let some put := m.exports.lookup "put" | throw (IO.userError "missing put")
  let some (.call store) := (m.funcs[put]?.map Func.code).getD [] |>.find? (· matches .call _) |
    throw (IO.userError "missing linked store")
  -- A read-only slice cannot reach the writable callee of another module.
  rejectBody policy p m k [.get 0,.get 0,.get 2,.get 3,.call store,.iconst .w32 0,.ret,.end] "call contract"

/-- Read all three artifacts independently. For the small fixtures also
    compare the compiler's source contracts against handwritten oracles. -/
def exercise (dir : System.FilePath) (name : String) (oracle : Option WasmPolicy := none) : IO Unit := do
  let path := dir / (name ++ ".wasm")
  let bytes ← IO.FS.readBinFile path
  let policy ← IO.FS.readBinFile (dir / (name ++ ".policy"))
  let cert ← IO.FS.readBinFile (dir / (name ++ ".cert"))
  let some p := decodeWasmPolicy policy | throw (IO.userError s!"{path}: policy parse failed")
  if let some expected := oracle then
    unless p == expected do throw (IO.userError s!"{path}: unexpected policy {repr p}")
  let some m := decodeWasmCert p cert | throw (IO.userError s!"{path}: certificate parse failed")
  unless cert == certWire m do throw (IO.userError s!"{path}: noncanonical certificate")
  let check := checkWasmObject p m
  unless checkWasmObjectStatus policy cert bytes == 0 do
    for (c,f) in p.funcs.zip m.funcs do
      unless checkFunc p.toPolicy c f do
        let mut t : Types := {}
        for i in f.code do
          let some next := transfer p.toPolicy c f t i |
            throw (IO.userError s!"{path}: invalid {repr i}, stack {repr t.stack}")
          t := next
        throw (IO.userError s!"{path}: rejected function {repr f.sig} vs {repr c}")
    throw (IO.userError s!"{path}: module mismatch {repr m.exports}, {repr m.segments}")
  unless checkWasmObjectStatus policy cert (bytes.set! 0 1) == 1 do
    throw (IO.userError s!"{path}: accepted object mutation")
  lockstepChecks policy p m
  bitChecks policy p m
  linkChecks policy p m
  if oracle.isNone then
    IO.println s!"{path}: {m.funcs.length} functions certified"
    return
  unless checkWasmObjectStatus (policy.push 0) cert bytes == 2 &&
      checkWasmObjectStatus policy (cert.push 0) bytes == 2 &&
      checkWasmObjectStatus (policy.extract 0 (policy.size-1)) cert bytes == 2 &&
      checkWasmObjectStatus policy (cert.extract 0 (cert.size-1)) bytes == 2 do
    throw (IO.userError s!"{path}: malformed wire accepted")
  exerciseMachine m
  rejectUnsafe policy p m
  if check (bytes.push 0) then throw (IO.userError "accepted trailing byte")
  if checkWasmObject { p with exports := [] } m bytes then throw (IO.userError "accepted wrong ABI")
  for h : i in [:bytes.size] do
    if check (bytes.extract 0 i) then throw (IO.userError s!"accepted truncation at {i}")
    for bit in [:8] do
      if check (bytes.set! i (bytes[i] ^^^ (1 <<< bit.toUInt8))) then
        throw (IO.userError s!"accepted mutation at {i}, bit {bit}")
  IO.println s!"{path}: {bytes.size} prefixes and {8*bytes.size} bit flips rejected"

def runFixtures (dir : System.FilePath) : IO Unit := do
  for (name,p) in [("find_byte",findPolicy), ("paeth_select",paethPolicy), ("suite",testPolicy),
                    ("simd",simdPolicy)] do
    exercise dir name (some p)
  for name in ["select","search","tree","pool","codec","raytracer",
      "calls","floats","slot_uninit","d_split","split_views","linked","bits"] do exercise dir name
  IO.println "WASM_OBJECT_OK"

end MallowCert.Wasm

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixture directory")
  MallowCert.Wasm.runFixtures dir

open Lean in
run_cmd do
  let env ← getEnv
  let modules := [`MallowCert.Wasm.Ct, `MallowCert.Wasm.Requires, `MallowCert.WasmMach, `MallowCert.WasmMachine, `MallowCert.WasmCertify,
                  `MallowCert.WasmObject, `MallowCert.WasmFfi, `MallowCert.Wasm.EncodeSound]
  let mut count : Nat := 0
  for (name, ci) in env.constants do
    let owned := match env.getModuleIdxFor? name with
      | some idx => modules.contains env.header.moduleNames[idx.toNat]!
      | none => (`MallowCert.Wasm).isPrefixOf (privateToUserName name)
    unless owned do continue
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete Wasm declaration {name}"
    if ci.isAxiom then throwError "Unexpected Wasm axiom {name}"
    unless ci.isTheorem do continue
    count := count + 1
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
  if count == 0 then throwError "Wasm audit did not run"
  logInfo m!"Audited {count} Wasm theorems, 0 bv_decide checks, 0 forbidden axioms, 0 sorry"
