import MallowCert.Core.Ieee754
open MallowCert.Core.Ieee754 FpFormat

private def values (f : FpFormat) (p : FpProfile) (a b c : Nat) : List Nat :=
  let x := BitVec.ofNat f.width a
  let y := BitVec.ofNat f.width b
  let z := BitVec.ofNat f.width c
  let i := BitVec.ofNat 32 a
  let j := BitVec.ofNat 64 a
  let other := if f == binary32 then binary64 else binary32
  let math := fun (p : FpProfile) m => [(f.add p m x y).toNat, (f.sub p m x y).toNat,
    (f.mul p m x y).toNat, (f.div p m x y).toNat, (f.sqrt p m x).toNat] ++
    (if p.minMaxRule == .wasmMinMax then [] else [(f.fma p m x y z).toNat])
  [(f.negOp p x).toNat, (f.absOp p x).toNat] ++ math p .rne ++
    [(f.min p x y).toNat, (f.max p x y).toNat, (f.cmpEq p x y).toNat,
     (f.cmpLt p x y).toNat, (f.cmpLe p x y).toNat, (f.cmpUnordered p x y).toNat,
     (f.convert other p .rne x).toNat,
     (f.fromInt .rne i.toInt).toNat, (f.fromInt .rne i.toNat).toNat,
     (f.fromInt .rne j.toInt).toNat, (f.fromInt .rne j.toNat).toNat,
     (f.trunc p 32 true x).toNat, (f.trunc p 32 false x).toNat,
     (f.trunc p 64 true x).toNat, (f.trunc p 64 false x).toNat] ++
    (if p.nanRule == .arm then
      [(f.min arm64MinNumProfile x y).toNat, (f.max arm64MinNumProfile x y).toNat] ++
      math arm64DnProfile .rne ++
      [(f.min arm64DnProfile x y).toNat, (f.max arm64DnProfile x y).toNat] else []) ++
    (if p.minMaxRule == .x86Second || p.nanRule == .arm then
      [RoundMode.rtz, .rdn, .rup].flatMap (math p) ++ [(f.mulUnderflow p .rne x y).toNat] else [])

def main (args : List String) : IO Unit := do
  let p ← match args with
    | ["x86"] => pure x86SseProfile
    | ["arm"] => pure arm64DefaultProfile
    | ["wasm"] => pure wasm32Profile
    | ["rn"] => pure ptxRnProfile
    | ["ftz"] => pure ptxFtzProfile
    | _ => throw (IO.userError "expected x86, arm, wasm, rn or ftz")
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let [some w, some a, some b, some c] := (line.trimAscii.toString.splitOn " ").map String.toNat?
      | throw (IO.userError "expected width a b c in decimal")
    unless w == 32 || w == 64 do throw (IO.userError "expected width 32 or 64")
    let row := values (if w == 32 then binary32 else binary64) p a b c
    IO.println (String.intercalate " " (row.map fun n => String.ofList (Nat.toDigits 16 n)))
