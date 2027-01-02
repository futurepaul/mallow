import RefWasm

open MallowCert.Wasm.Import RefWasm

-- V8 supplies the input bytes and independent expected results. Compare full
-- words, including the i64 upper bits. A trap or timeout also fails the run.
def main (args : List String) : IO Unit := do
  let [path, cases] := args | throw (IO.userError "expected wasm file and test vectors")
  unless (← IO.FS.readBinFile path) == wasmBytes do throw (IO.userError "stale RefWasm")
  let mut html := 0
  let mut blend := 0
  for line in (← IO.FS.lines cases) do
    let fields ← (line.splitOn " ").mapM fun s => do
      let some n := s.toNat? | throw (IO.userError "bad test vector")
      return n
    let arg := fun n => Val.i32 (BitVec.ofNat 32 n)
    let ok := match fields with
      | [c,v] => match html_classify_ref_wasm 64 [arg c] with
        | .ok (some (.i32 b)) _ => c == html && b.toNat == v
        | _ => false
      | [s,d,a,v] => match blend_ref_wasm 64 [arg s,arg d,arg a] with
        | .ok (some (.i64 b)) _ => b.toNat == v
        | _ => false
      | _ => false
    unless ok do throw (IO.userError s!"Wasm mismatch on V8 vector {line}")
    if fields.length == 2 then html := html+1 else blend := blend+1
  unless html == 256 && blend ≥ 10000 do throw (IO.userError "missing vectors")
  IO.println s!"Lean/V8 agree on {html} HTML bytes and {blend} blend triples"
