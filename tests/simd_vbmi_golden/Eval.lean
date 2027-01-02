import MallowCert.Core.Simd
import MallowCert.Machine

open MallowCert.Core.Simd
open MallowCert

private def hexDigit (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then 10 + (c.toNat - 'A'.toNat)
  else 0

private def parseBytesHex (s : String) : V := Id.run do
  let cs := s.toList.toArray
  let n := cs.size / 2
  let mut acc : Nat := 0
  for i in [:n] do
    let b := hexDigit cs[2 * i]! * 16 + hexDigit cs[2 * i + 1]!
    acc := acc ||| (b <<< (8 * i))
  return BitVec.ofNat 512 acc

private def parseU64Hex (s : String) : BitVec 64 := Id.run do
  let mut acc : Nat := 0
  for c in s.toList do
    acc := acc * 16 + hexDigit c
  return BitVec.ofNat 64 acc

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))

private def fmtBytesHex (v : V) (nbytes : Nat) : String := Id.run do
  let mut out := ""
  for i in [:nbytes] do
    let b := (lane .b8 v i).toNat
    out := out.push (hexChar (b / 16))
    out := out.push (hexChar (b % 16))
  return out

private def fmtU64Hex (x : BitVec 64) : String := Id.run do
  let mut out := ""
  let v := x.toNat
  for i in [:16] do
    let shift := 60 - 4 * i
    out := out.push (hexChar ((v >>> shift) % 16))
  return out

private def parseWidth : String → SimdWidth
  | "128" => .v128
  | "256" => .v256
  | _ => .v512

private def widthBytes : SimdWidth → Nat
  | .v128 => 16
  | .v256 => 32
  | .v512 => 64

private def evalCase (fields : List String) : String :=
  match fields with
  | ["permb", ws, idx, tbl] =>
    let w := parseWidth ws
    fmtBytesHex (permb w (parseBytesHex idx) (parseBytesHex tbl)) (widthBytes w)
  | ["pshufb", ws, tbl, idx] =>
    let w := parseWidth ws
    fmtBytesHex (pshufb w (parseBytesHex tbl) (parseBytesHex idx)) (widthBytes w)
  | ["permi2b", ws, s1, idx, s2] =>
    let w := parseWidth ws
    fmtBytesHex (permi2b w (parseBytesHex s1) (parseBytesHex idx) (parseBytesHex s2)) (widthBytes w)
  | ["compressb", ws, z, m, dst, src] =>
    let w := parseWidth ws
    fmtBytesHex (compressb w (parseU64Hex m) (z == "1") (parseBytesHex dst) (parseBytesHex src)) (widthBytes w)
  | ["expandb", ws, z, m, dst, src] =>
    let w := parseWidth ws
    fmtBytesHex (expandb w (parseU64Hex m) (z == "1") (parseBytesHex dst) (parseBytesHex src)) (widthBytes w)
  | ["roundtrip", ws, m, src] =>
    let w := parseWidth ws
    let mask := parseU64Hex m
    fmtBytesHex (compressb w mask true 0 (expandb w mask true 0 (parseBytesHex src))) (widthBytes w)
  | ["movb2m", ws, src] =>
    let w := parseWidth ws
    fmtU64Hex (movb2m w (parseBytesHex src))
  | ["cmpeqb", ws, a, b] =>
    let w := parseWidth ws
    fmtU64Hex (cmpbMask w false (parseBytesHex a) (parseBytesHex b))
  | ["cmpgtb", ws, a, b] =>
    let w := parseWidth ws
    fmtU64Hex (cmpbMask w true (parseBytesHex a) (parseBytesHex b))
  | ["maskalu", ws, a, b] =>
    let mw : MaskWidth := match ws with | "16" => .w16 | "32" => .w32 | _ => .w64
    let va := parseU64Hex a
    let vb := parseU64Hex b
    String.intercalate "," [
      fmtU64Hex (evalMaskAlu .kand mw va vb),
      fmtU64Hex (evalMaskAlu .kor mw va vb),
      fmtU64Hex (evalMaskAlu .kxor mw va vb),
      fmtU64Hex (evalMaskAlu .knot mw va va)
    ]
  | ["palignr128", imm, hi, lo] =>
    let k := imm.toNat?.getD 0
    fmtBytesHex (palignr .v128 (parseBytesHex hi) (parseBytesHex lo) k) 16
  | _ => "ERROR_BAD_CASE"

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then continue
    let parts := trimmed.splitOn " "
    match parts with
    | id :: hw :: rest =>
      let want := evalCase rest
      if hw != want then
        IO.eprintln s!"MISMATCH case={id} op={rest.headD "?"} hw={hw} lean={want}"
        IO.Process.exit 1
    | _ =>
      IO.eprintln s!"BAD LINE: {trimmed}"
      IO.Process.exit 1
  IO.println "LEAN_SILICON_MATCH_OK"
