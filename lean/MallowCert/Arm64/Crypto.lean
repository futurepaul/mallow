import MallowCert.Arm64Mach

namespace MallowCert.Arm64

/-! Architectural results on little-endian vector lanes. These specification
    functions run in the verifier, not in the generated instruction stream. -/
private abbrev Block := BitVec 128
private abbrev W := BitVec 32

private def xtime (x : UInt8) : UInt8 :=
  (x <<< 1) ^^^ (if x &&& 128 == 0 then 0 else 0x1b)

private def gfMul (x y : UInt8) : UInt8 :=
  ((List.range 8).foldl (fun (z, a) i =>
    (if (y >>> i.toUInt8) &&& 1 == 1 then z ^^^ a else z, xtime a)) (0,x)).1

private def subByte (x : UInt8) : UInt8 :=
  -- x^254 (including 0 → 0), then the AES affine transformation.
  let y := ((List.range 7).foldl (fun (a,z) _ =>
    let b := gfMul a a
    (b, gfMul z b)) (x,1)).2
  let rol := fun (n : UInt8) => (y <<< n) ||| (y >>> (8-n))
  y ^^^ rol 1 ^^^ rol 2 ^^^ rol 3 ^^^ rol 4 ^^^ 0x63

private def blockBytes (f : Nat → UInt8) : Block :=
  (List.range 16).foldl (fun b i => b ||| (BitVec.ofNat 128 (f i).toNat <<< (8*i))) 0

private def aese (d n : Block) : Block :=
  blockBytes fun i => subByte (((d ^^^ n) >>> (8*((i + 4*(i%4))%16))).toNat.toUInt8)

private def aesmc (n : Block) : Block :=
  blockBytes fun i =>
    let b := fun j => (n >>> (8*(4*(i/4) + (i+j)%4))).toNat.toUInt8
    xtime (b 0 ^^^ b 1) ^^^ b 1 ^^^ b 2 ^^^ b 3

private def pmull (a b : Block) (shift : Nat) : Block :=
  let x := (a >>> shift) &&& 0xffffffffffffffff
  (List.range 64).foldl (fun z i => if b.getLsbD (i+shift) then z ^^^ (x <<< i) else z) 0

private def getW (x : Block) (i : Nat) : W := (x >>> (32*i)).truncate 32
private def packW (a b c d : W) : Block := d ++ c ++ b ++ a

private def sigma0 (x : W) := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)
private def sigma1 (x : W) := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

private def su0 (d n : Block) : Block :=
  let z := fun i => getW d i + sigma0 (getW d (i+1))
  packW (z 0) (z 1) (z 2) (getW d 3 + sigma0 (getW n 0))

private def su1 (d n m : Block) : Block :=
  let a := getW d 0 + getW n 1 + sigma1 (getW m 2)
  let b := getW d 1 + getW n 2 + sigma1 (getW m 3)
  packW a b (getW d 2 + getW n 3 + sigma1 a) (getW d 3 + getW m 0 + sigma1 b)

private def shaRounds (abcd efgh wk : Block) : Block × Block :=
  (List.range 4).foldl (fun (l,r) i =>
    let a := getW l 0
    let b := getW l 1
    let c := getW l 2
    let e := getW r 0
    let f := getW r 1
    let g := getW r 2
    let t := getW r 3 + (e.rotateRight 6 ^^^ e.rotateRight 11 ^^^ e.rotateRight 25) +
      ((e &&& f) ^^^ (~~~e &&& g)) + getW wk i
    let u := (a.rotateRight 2 ^^^ a.rotateRight 13 ^^^ a.rotateRight 22) +
      ((a &&& b) ^^^ (b &&& c) ^^^ (c &&& a))
    (packW (t+u) a b c, packW (getW l 3 + t) e f g)) (abcd,efgh)

def crypto2Result (op : Crypto2) (d n : Block) : Block :=
  match op with
  | .aese => aese d n
  | .aesmc => aesmc n
  | .sha256su0 => su0 d n

def crypto3Result (op : Crypto3) (d n m : Block) : Block :=
  match op with
  | .pmull => pmull n m 0
  | .pmull2 => pmull n m 64
  | .sha256h => (shaRounds d n m).1
  | .sha256h2 => (shaRounds n d m).2
  | .sha256su1 => su1 d n m

end MallowCert.Arm64
