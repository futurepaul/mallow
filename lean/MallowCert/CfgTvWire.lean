/- CFG translation-validation witness formats. All multi-byte fields are
   little endian. Keep byte tags as UInt8 through dispatch so the decoders
   can match the same constants that mw-gen-blood exports. -/
namespace MallowCert.CfgTvWire

def x86Magic : UInt32 := 0x31543658 -- X6T1
def armMagic : UInt32 := 0x31543641 -- A6T1
def wasmMagic : UInt32 := 0x31543357 -- W3T1
def ptxMagic : UInt32 := 0x31545850 -- PXT1
def homeAbsent : UInt32 := 0xffffffff
def homeImm : UInt32 := 0xfffffffe
def noResult : UInt32 := 0xffffffff
def homeInvalid : UInt32 := 31
def homeFrame : UInt32 := 32
def x86HomeCaller : UInt32 := homeFrame + 131072 -- word offsets
def armHomeCaller : UInt32 := homeFrame + 4096 -- byte offsets
def x86MaxWords : UInt32 := 256

-- Operation tags. Unused values are rejected by each target.
@[match_pattern] def opNop : UInt8 := 0
@[match_pattern] def opConst : UInt8 := 1
@[match_pattern] def opCopy : UInt8 := 2
@[match_pattern] def opCast : UInt8 := 3
@[match_pattern] def opUnop : UInt8 := 4
@[match_pattern] def opBinop : UInt8 := 5
@[match_pattern] def opSelect : UInt8 := 6
@[match_pattern] def opLoad : UInt8 := 7
@[match_pattern] def opStore : UInt8 := 8
@[match_pattern] def opCall : UInt8 := 9
@[match_pattern] def opMulHi : UInt8 := 10
@[match_pattern] def opMin : UInt8 := 11
@[match_pattern] def opMax : UInt8 := 12
@[match_pattern] def opCopyPair : UInt8 := 13
@[match_pattern] def opGlobalAddr : UInt8 := 14
@[match_pattern] def opLoadGlobal : UInt8 := 15
@[match_pattern] def opStoreGlobal : UInt8 := 16
@[match_pattern] def opBit : UInt8 := 17
@[match_pattern] def opRawCopy : UInt8 := 18
@[match_pattern] def opMinU64 : UInt8 := 19
@[match_pattern] def opMaxU64 : UInt8 := 20

-- Native SIMD operations and target-specific extensions.
@[match_pattern] def x86OpLoadLayout : UInt8 := 21
@[match_pattern] def x86OpStoreLayout : UInt8 := 22
@[match_pattern] def opSimdLoad : UInt8 := 23
@[match_pattern] def opSimdStore : UInt8 := 24
@[match_pattern] def opSimdFromGpr : UInt8 := 25
@[match_pattern] def opSimdToGpr : UInt8 := 26
@[match_pattern] def x86OpPrefixMask : UInt8 := 27
@[match_pattern] def x86OpSpillArgs : UInt8 := 28
@[match_pattern] def x86OpReload : UInt8 := 29
@[match_pattern] def x86OpStoreFloat : UInt8 := 30
@[match_pattern] def x86OpFromBits : UInt8 := 31
@[match_pattern] def x86OpToBits : UInt8 := 32
@[match_pattern] def x86OpSqrt : UInt8 := 33
@[match_pattern] def x86OpCallReload : UInt8 := 34
@[match_pattern] def x86OpRound : UInt8 := 35
@[match_pattern] def x86OpTrunc : UInt8 := 36

-- Prefix on a native operation. The ordinary scalar projection follows.
@[match_pattern] def opSimd : UInt8 := 37
@[match_pattern] def opScalarFp : UInt8 := 38
@[match_pattern] def x86OpMaskToGpr : UInt8 := 39
@[match_pattern] def x86OpMaskFromGpr : UInt8 := 40

@[match_pattern] def opAddOvf : UInt8 := 41
@[match_pattern] def opSubOvf : UInt8 := 42
@[match_pattern] def opMulOvf : UInt8 := 43
@[match_pattern] def opAddCarry : UInt8 := 44
@[match_pattern] def opSubBorrow : UInt8 := 45
@[match_pattern] def opGuard : UInt8 := 46

-- The same byte may name different operations in different formats.
@[match_pattern] def armOpFloat : UInt8 := 28
@[match_pattern] def wasmOpFloat : UInt8 := 21

-- Terminators. Each branch carries its edge substitution inline.
@[match_pattern] def exitVoid : UInt8 := 0
@[match_pattern] def exitValue : UInt8 := 1
@[match_pattern] def exitBr : UInt8 := 2
@[match_pattern] def exitCondBr : UInt8 := 3
@[match_pattern] def exitUnreachable : UInt8 := 4
@[match_pattern] def exitSwitch : UInt8 := 5
@[match_pattern] def exitTailCallTable : UInt8 := 6

-- Binary operations, including comparisons and logical operations.
@[match_pattern] def binAdd : UInt8 := 0
@[match_pattern] def binSub : UInt8 := 1
@[match_pattern] def binMul : UInt8 := 2
@[match_pattern] def binDiv : UInt8 := 3
@[match_pattern] def binRem : UInt8 := 4
@[match_pattern] def binBitAnd : UInt8 := 5
@[match_pattern] def binBitOr : UInt8 := 6
@[match_pattern] def binBitXor : UInt8 := 7
@[match_pattern] def binShl : UInt8 := 8
@[match_pattern] def binShr : UInt8 := 9
@[match_pattern] def binEq : UInt8 := 10
@[match_pattern] def binNe : UInt8 := 11
@[match_pattern] def binLt : UInt8 := 12
@[match_pattern] def binLe : UInt8 := 13
@[match_pattern] def binGt : UInt8 := 14
@[match_pattern] def binGe : UInt8 := 15
@[match_pattern] def binAnd : UInt8 := 16
@[match_pattern] def binOr : UInt8 := 17

-- Unary and scalar bit operations.
@[match_pattern] def unNeg : UInt8 := 0
@[match_pattern] def unNot : UInt8 := 1
@[match_pattern] def unBitNot : UInt8 := 2
@[match_pattern] def bitSwap : UInt8 := 0
@[match_pattern] def bitRev16 : UInt8 := 1
@[match_pattern] def bitRbit : UInt8 := 2
@[match_pattern] def bitClz : UInt8 := 3
@[match_pattern] def bitCtz : UInt8 := 4
@[match_pattern] def bitPopcnt : UInt8 := 5
def bitInvalid : UInt8 := 255

-- Floating-point intrinsics. A6T1 and W3T1 reverse floor and ceil.
@[match_pattern] def armFpSqrt : UInt8 := 0
@[match_pattern] def armFpFloor : UInt8 := 1
@[match_pattern] def armFpCeil : UInt8 := 2
@[match_pattern] def armFpTrunc : UInt8 := 3
@[match_pattern] def armFpFma : UInt8 := 4
@[match_pattern] def wasmFpSqrt : UInt8 := 0
@[match_pattern] def wasmFpCeil : UInt8 := 1
@[match_pattern] def wasmFpFloor : UInt8 := 2
@[match_pattern] def wasmFpTrunc : UInt8 := 3
@[match_pattern] def wasmFpF32ToBits : UInt8 := 4
@[match_pattern] def wasmFpF64ToBits : UInt8 := 5
@[match_pattern] def wasmFpF32FromBits : UInt8 := 6
@[match_pattern] def wasmFpF64FromBits : UInt8 := 7

-- Scalar types. Native auxiliary words use u64, Wasm lengths use u32.
@[match_pattern] def tyU64 : UInt8 := 0
@[match_pattern] def tyU8 : UInt8 := 1
@[match_pattern] def tyI8 : UInt8 := 2
@[match_pattern] def tyU16 : UInt8 := 3
@[match_pattern] def tyI16 : UInt8 := 4
@[match_pattern] def tyU32 : UInt8 := 5
@[match_pattern] def tyI32 : UInt8 := 6
@[match_pattern] def tyBool : UInt8 := 7
@[match_pattern] def tyI64 : UInt8 := 8
@[match_pattern] def tyF32 : UInt8 := 9
@[match_pattern] def tyF64 : UInt8 := 10
@[match_pattern] def armTyV128 : UInt8 := 11
def wasmTyVoid : UInt8 := 9
def wasmTyF32 : UInt8 := 10
def wasmTyF64 : UInt8 := 11

-- Global signedness and absent SIMD mask/lane.
def flagUnsigned : UInt8 := 0
def flagSigned : UInt8 := 1
def noMask : UInt8 := 0

-- A checked row has a body. A skipped row ends after its reason byte.
def checkedRow : UInt8 := 0
def skipUnsafe : UInt8 := 1
def skipFuel : UInt8 := 2
def skipGuard : UInt8 := 3
def skipStorage : UInt8 := 4
def skipType : UInt8 := 5
def skipStackArgs : UInt8 := 6
def skipAsm : UInt8 := 7
def skipIntrinsic : UInt8 := 8
def skipExtended : UInt8 := 9

-- Native reason 6 is retired on ARM64. Reason 10 differs by target.
def x86SkipGuardedEnd : UInt8 := 10
def x86SkipStackFp : UInt8 := 11
def armSkipShortCircuitFp : UInt8 := 10

-- Wasm-specific reasons between the shared storage and extended IR codes.
def wasmSkipEdgeCast : UInt8 := 5
def wasmSkipVector : UInt8 := 6
def wasmSkipIntrinsic : UInt8 := 7
def wasmSkipPoolIndex : UInt8 := 8

end MallowCert.CfgTvWire
