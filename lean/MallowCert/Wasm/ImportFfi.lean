import MallowCert.Wasm.ImportDecode

namespace MallowCert.Wasm.Import

/-- CLI bridge. A zero tag carries a diagnostic. A one tag carries the
validated function export names, each prefixed by its UTF-8 length (u32 LE).
Names may themselves contain newlines, punctuation or NUL. -/
@[export mw_lean_wasm_exports]
def exportNames (bytes : ByteArray) : ByteArray := Id.run do
  match decodeModule bytes with
  | .error e => return (ByteArray.empty.push 0) ++ e.toUTF8
  | .ok m =>
    let mut out := ByteArray.empty.push 1
    for (name,_) in m.exports do
      let bs := name.toUTF8
      for i in [:4] do out := out.push (bs.size >>> (8*i)).toUInt8
      out := out ++ bs
    return out

theorem exportNames_error {bytes e} (h : decodeModule bytes = .error e) :
    exportNames bytes = (ByteArray.empty.push 0) ++ e.toUTF8 := by
  simp [exportNames, h]

end MallowCert.Wasm.Import
