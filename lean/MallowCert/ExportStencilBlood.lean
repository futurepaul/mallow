import Lean
import MallowCert.Core.Stencil

/-! Generate `pkg/jit/src/stencil_gen.blood` directly from `MallowCert.Core.Stencil`.
    Supports `--write` (default) and `--check` (fails nonzero if file is stale). -/
namespace MallowCert.ExportStencil
open MallowCert.Core.Stencil

private def hexU8 (v : UInt8) : String :=
  let n := v.toNat
  let hi := n / 16
  let lo := n % 16
  let dig := fun d => if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)
  s!"0x{dig hi}{dig lo}"

private def renderI64 (v : Int) : String :=
  if v == INT64_MIN then "STENCIL_I64_MIN"
  else if v == INT64_MAX then "STENCIL_I64_MAX"
  else if v == INT32_MIN then "STENCIL_I32_MIN"
  else if v == INT32_MAX then "STENCIL_I32_MAX"
  else toString v

private def renderHoleKind : HoleKind → String
  | .imm32 => ".Imm32"
  | .imm64 => ".Imm64"
  | .rel32Target => ".Rel32Target"

private def renderHole (h : PatchHole) : String :=
  s!"PatchHole \{ offset: {h.offset}, width: {h.width}, kind: {renderHoleKind h.kind}, min_val: {renderI64 h.minVal}, max_val: {renderI64 h.maxVal}, arg_slot: {h.argSlot} }"

private def chunkBytes : List UInt8 → List (List UInt8)
  | [] => []
  | y :: ys => (y :: ys).take 12 :: chunkBytes ((y :: ys).drop 12)
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

private def renderByteRows (indent : String) (ba : ByteArray) : String :=
  let rows := (chunkBytes ba.data.toList).map fun row =>
    indent ++ ", ".intercalate (row.map hexU8)
  ",\n".intercalate rows

private def renderStencil (s : StencilDef) : String :=
  let bytesBlock :=
    if s.bytes.size == 0 then "[]"
    else "[\n" ++ renderByteRows "                " s.bytes ++ "\n            ]"
  let holesBlock :=
    if s.holes.isEmpty then "[]"
    else "[\n" ++ ",\n".intercalate (s.holes.map fun h => "                " ++ renderHole h) ++ "\n            ]"
  s!"        StencilDef \{
            id: {s.id}
            name: \"{s.name}\"
            bytes: {bytesBlock}
            holes: {holesBlock}
            stack_delta: {s.stackDelta}
            max_stack_need: {s.maxStackNeed}
            is_entry: {s.isEntry}
            is_terminator: {s.isTerminator}
            reads_mem_bounded: {s.readsMemBounded}
            charges_fuel: {s.chargesFuel}
        }"

private def header : String :=
  "// GENERATED FROM lean/MallowCert/Core/Stencil.lean — DO NOT EDIT BY HAND\nnamespace mallow_jit"

private def constants : String :=
  s!"// Verified Copy-and-Patch JIT constants and range caps from Lean Core/Stencil.lean.
pub const STENCIL_INT3: u8 = {hexU8 INT3_BYTE}
pub const STENCIL_I32_MIN: i64 = {INT32_MIN}
pub const STENCIL_I32_MAX: i64 = {INT32_MAX}
pub const STENCIL_I64_MIN: i64 = -9223372036854775807 - 1
pub const STENCIL_I64_MAX: i64 = {INT64_MAX}
pub const STENCIL_SLOT_CAP_DEFAULT: u64 = {SLOT_CAP_DEFAULT}
pub const STENCIL_MAX_LOCALS: u64 = {MAX_LOCALS}
pub const STENCIL_MAX_FUEL_CHARGE: u64 = {MAX_FUEL_CHARGE}
pub const STENCIL_MAX_STACK_SLOTS: u64 = {MAX_STACK_SLOTS}
pub const STENCIL_COUNT: u64 = {vmCatalog.size}

pub const STENCIL_PROLOGUE: u64 = {STENCIL_PROLOGUE}
pub const STENCIL_LOAD_CONST: u64 = {STENCIL_LOAD_CONST}
pub const STENCIL_LOAD_LOCAL: u64 = {STENCIL_LOAD_LOCAL}
pub const STENCIL_STORE_LOCAL: u64 = {STENCIL_STORE_LOCAL}
pub const STENCIL_ADD_I64: u64 = {STENCIL_ADD_I64}
pub const STENCIL_SUB_I64: u64 = {STENCIL_SUB_I64}
pub const STENCIL_MUL_I64: u64 = {STENCIL_MUL_I64}
pub const STENCIL_XOR_I64: u64 = {STENCIL_XOR_I64}
pub const STENCIL_ADD_IMM: u64 = {STENCIL_ADD_IMM}
pub const STENCIL_CMP_LT_JMP: u64 = {STENCIL_CMP_LT_JMP}
pub const STENCIL_JMP_BACK_FUEL: u64 = {STENCIL_JMP_BACK_FUEL}
pub const STENCIL_LOAD_HEAP: u64 = {STENCIL_LOAD_HEAP}
pub const STENCIL_STORE_HEAP: u64 = {STENCIL_STORE_HEAP}
pub const STENCIL_RET_ACC: u64 = {STENCIL_RET_ACC}"

private def types : String :=
  "/// Kind of mutable operand hole inside a certified x86-64 stencil.
@derive(Copy, Eq, Show)
pub enum HoleKind {
    Imm32
    Imm64
    Rel32Target
}

/// Expected byte width of a patch hole, matching Lean `HoleKind.expectedWidth`.
pub fn HoleKind.expected_width(kind: HoleKind) -> u64 {
    match kind {
        .Imm32 => 4
        .Imm64 => 8
        .Rel32Target => 4
    }
}

/// Declared mutable operand hole inside a certified stencil template.
@derive(Copy, Eq, Show)
pub struct PatchHole {
    pub offset: u64
    pub width: u64
    pub kind: HoleKind
    pub min_val: i64
    pub max_val: i64
    pub arg_slot: u64
}

/// One Lean-certified x86-64 stencil template and its ABI/safety metadata.
@derive(Eq, Show)
pub struct StencilDef {
    pub id: u64
    pub name: str
    pub bytes: Vec<u8>
    pub holes: Vec<PatchHole>
    pub stack_delta: i64
    pub max_stack_need: u64
    pub is_entry: bool
    pub is_terminator: bool
    pub reads_mem_bounded: bool
    pub charges_fuel: bool
}"

private def catalogFn : String :=
  let entries := vmCatalog.toList.map renderStencil
  "/// Lean-verified 14-stencil x86-64 VM catalog (proved valid by `vmCatalog_valid`).
pub fn vm_stencil_catalog() -> Vec<StencilDef> {
    [
" ++ ",\n".intercalate entries ++ "
    ]
}"

private def goldenFixture : String :=
  match checkAndStitchCode vmCatalog goldenSumHeapProg 4096 64 with
  | .error _ => "// ERROR: Lean golden fixture failed to stitch"
  | .ok (code, starts, total) =>
      let startsStr := ", ".intercalate (starts.map toString)
      "/// Lean-evaluated golden stitched machine code for `goldenSumHeapProg` (" ++ toString total ++ " bytes).
pub fn golden_sum_heap_expected_bytes() -> Vec<u8> {
    [
" ++ renderByteRows "        " code ++ "
    ]
}

/// Lean-evaluated per-instruction byte starts for `goldenSumHeapProg`.
pub fn golden_sum_heap_expected_starts() -> Vec<u64> {
    [" ++ startsStr ++ "]
}"

def generate : String :=
  "\n\n".intercalate [header, constants, types, catalogFn, goldenFixture] ++ "\n"

end MallowCert.ExportStencil

def MallowCert.exportStencilBlood : String := MallowCert.ExportStencil.generate

def main (args : List String) : IO UInt32 := do
  unless args == [] || args == ["--write"] || args == ["--check"] do
    IO.eprintln "usage: mw-gen-stencil [--write|--check]"
    return 2
  let path : System.FilePath := "../pkg/jit/src/stencil_gen.blood"
  let generated := MallowCert.exportStencilBlood
  if ← path.pathExists then
    if (← IO.FS.readBinFile path) == generated.toUTF8 then
      return 0
  if args == ["--check"] then
    IO.eprintln s!"Stale {path}. Run lake exe mw-gen-stencil --write from lean/."
    return 1
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile path generated
  return 0
