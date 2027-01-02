/- Source-policy wire values shared by the decoders and mw-gen-blood.
   Four-byte magic words are little endian. Boolean fields (including write
   permissions) accept exactly the two encodings below. -/
namespace MallowCert.PolicyWire

@[match_pattern] def flagOff : UInt8 := 0
@[match_pattern] def flagOn : UInt8 := 1
def maskBits : UInt32 := 64

-- MWP1. Capabilities, slots and field spans are shared with MWC1.
def x86Magic : UInt32 := 0x3150574d
def x86HeaderBytes : UInt32 := 12 -- magic + schema fingerprint
def x86GuestMarker : UInt32 := 0xffffffff
def x86GuestVersion : UInt8 := 1
def x86ProtectedMarker : UInt32 := 0xfffffffe
def x86NoFuel : UInt8 := 255
@[match_pattern] def x86Scalar : UInt8 := 0
@[match_pattern] def x86Raw : UInt8 := 1
@[match_pattern] def x86Ptr : UInt8 := 2
@[match_pattern] def x86Slice : UInt8 := 3
@[match_pattern] def x86OptPtr : UInt8 := 4
@[match_pattern] def x86GuardedSlice : UInt8 := 5
def x86NoFields : UInt32 := 0
def x86ArgRegs : UInt32 := 6
def x86WordBytes : UInt32 := 8
def x86StackId : UInt32 := 16
def x86MemoryBit : UInt32 := 16
def x86StackBit : UInt32 := 17
def x86VectorBit : UInt32 := 32
def x86ReservedBits : UInt32 := 0xfffc0000
def x86MaxBytes : UInt32 := 128 * 1024 * 1024
def x86MaxRows : UInt32 := 4096
def x86MaxName : UInt32 := 4096
def x86MaxArgs : UInt32 := 256
def x86MaxRegions : UInt32 := x86ArgRegs + x86MaxArgs

-- A6P1. The low three bits select one of six formats. The remaining
-- flags request hermetic checks, requires, volatile, fuel and constant time.
def armMagic : UInt32 := 0x31503641
def armFormatOffset : UInt32 := 4
def armFormatMask : UInt8 := 0x07
def armHermetic : UInt8 := 0x08
@[match_pattern] def armLeafElf : UInt8 := 0
@[match_pattern] def armLeafMachO : UInt8 := 1
def armModuleElf : UInt8 := 2
def armModuleMachO : UInt8 := 3
def armWideElf : UInt8 := 4
def armWideMachO : UInt8 := 5
def armVolatile : UInt8 := 0x20
def armFuel : UInt8 := 0x40
def armConstTime : UInt8 := 0x80
def armArgRegs : UInt8 := 8
def armStackBase : UInt8 := 128
def armStackEnd : UInt8 := 248 -- exclusive
def armAbsent : UInt8 := 255 -- fixed pointer count or absent fuel register
@[match_pattern] def armGuardedRead : UInt8 := 2
@[match_pattern] def armGuardedWrite : UInt8 := 3
def armWidth8 : UInt8 := 1
def armWidth16 : UInt8 := 2
def armWidth32 : UInt8 := 4
def armWidth64 : UInt8 := 8
def armArgBytes : UInt32 := 5 -- u32 offset + u8 width
def armArrayBytes : UInt32 := 8 -- u32 offset + u32 size
def armMaxArrays : UInt32 := 512
def armMaxName : UInt32 := 65535
def armMaxNarrow : UInt32 := 255
def armSymbolLimit : UInt32 := 0x1000000 -- exclusive
def armStackBudget : UInt32 := 4096

-- Wasm uses ASCII MWP followed by a binary version, not ASCII MWP1.
-- Signature and value type bytes come from WasmMach.
def wasmMagic : String := "MWP"
def wasmVersion : UInt8 := 1
def wasmProtectedVersion : UInt8 := 2
def wasmHermetic : UInt8 := 8
def wasmConstTime : UInt8 := 16
def wasmTable : UInt8 := 32
@[match_pattern] def wasmSlice : UInt8 := 0
@[match_pattern] def wasmPtr : UInt8 := 1
@[match_pattern] def wasmStatic : UInt8 := 2
def wasmNoResult : UInt8 := 0
def wasmOneResult : UInt8 := 1
def wasmNoFuel : UInt32 := 0
def wasmFuelBias : UInt32 := 1

-- PTP1 uses text tags. Bare scalar names mean f32 and bare buffer names
-- mean four-byte elements. The decoder also bounds the tagged names.
def ptxMagic : UInt32 := 0x31505450
def ptxSeparator : String := ":"
def ptxParam : String := "param_"
def ptxPtrSuffix : String := "_ptr"
def ptxLenSuffix : String := "_len"
def ptxF32 : String := ""
@[match_pattern] def ptxU32 : String := "u32"
@[match_pattern] def ptxS32 : String := "s32"
@[match_pattern] def ptxU64 : String := "u64"
def ptxStride : UInt32 := 4
def ptxMaxName : UInt32 := 1024
def ptxMaxElement : UInt32 := ptxMaxName + 21
def ptxMaxScalar : UInt32 := ptxMaxName + 4
def ptxMaxArgs : UInt32 := 256

end MallowCert.PolicyWire
