import MallowCert.Core.ColdFrame
import MallowCert.Arm64.Fuel
import MallowCert.Arm64.Step

namespace MallowCert.Arm64.Cold
open Core.ColdFrame

def registers : List Arm64VReg :=
  [.v1,.v2,.v3,.v4,.v5,.v6,.v7,.v16,.v17,.v18,.v19,.v20,.v21,.v22,.v23,
   .v24,.v25,.v26,.v27,.v28,.v29,.v30,.v31]
def lanes := registers.map (·.code.toNat)
def count := lanes.length

/-- Use the same address analysis as the safety checker, including
    indirectly addressed stack arrays. -/
def apart (p : Arm64Policy) (a : Abs) (frame : Nat) (base : R) (off : Offset) (size : Nat) : Bool :=
  let pl := match off with
    | .unscaled _ => none
    | .scaled k => place p a base (k.toNat*size) size true
    | .index m scale => placeIndex p a base m (if scale then size else 1) size true
  match pl with
  | some .region => true
  | some (.slot o) => o+size+8*count ≤ frame
  | some (.range _ hi) => hi+8*count ≤ frame
  | none => false

def action (p : Arm64Policy) (facts : Nat → List Abs) (frame start pc : Nat) (i : Arm64Insn) : Action :=
  let store := fun base off size =>
    if (facts pc).all (fun a => apart p (prep p pc i a) frame base off size)
      then Action.body else .invalid
  match i with
  | .stp .. => .enter
  | .mov .w64 .x15 _ | .mov .w64 .x29 .sp | .addImm false .w64 .x29 .sp _ =>
      if pc < start then .enter else .body
  | .addImm sub .w64 .sp .sp k =>
      if k.toNat != frame then .invalid else if sub then .enter else .leave
  | .adjustSP .. => .invalid
  | .ldp .. => .leave
  | .ret => .ret
  | .memF .w64 save t .sp (.scaled k) =>
    let r := t.code.toNat
    let j := lanes.idxOf r
    if j < count && (k.toNat+j+1)*8 == frame then
      if save then .save j else .restore j
    else if save && (k.toNat+1+count)*8 > frame then .invalid else .body
  | .memF w true _ base off => store base off (w.bits / bitsPerByte)
  | .strQ _ base off => store base off 16
  | .mem op _ base off => if op.shape.2.1 then store base off op.shape.1 else .body
  | _ => .body

def row (p : Arm64Policy) (code : Array Arm64Insn) (facts : Nat → List Abs)
    (frame start pc : Nat) : Row :=
  match code[pc]? with
  | none => ⟨.invalid,[]⟩
  | some i => ⟨action p facts frame start pc i,exits code pc i⟩

def layout (p : Arm64Policy) (code : Array Arm64Insn) : Option (Nat × Nat) := Id.run do
  for pc in [p.start:p.stop] do
    match code[pc]? with
    | some (.stp ..) | some (.mov .w64 .x15 _) | some (.mov .w64 .x29 .sp)
    | some (.addImm false .w64 .x29 .sp _) => continue
    | some (.addImm true .w64 .sp .sp k) => return some (pc,k.toNat)
    | _ => break
  return none

def valid (p : Arm64Policy) (code : Array Arm64Insn) (facts : Nat → List Abs) : Bool :=
  match layout p code with
  | none => false
  | some (pc,frame) => frame ≥ count*8 && check count p.start p.stop (row p code facts frame pc)

theorem restores_d {p code facts pc frame entry exit s}
    (ok : valid p code facts = true) (shape : layout p code = some (pc,frame))
    (run : Reach (row p code facts frame pc) p.start entry exit s)
    (ret : (row p code facts frame pc exit).action = .ret) :
    ∀ i < count, s.reg i = entry i := by
  simp only [valid,shape,Bool.and_eq_true] at ok
  exact restored ok.2 run ret

/-- Concrete payload semantics for the scalar frame projection. -/
theorem store_payload {im : Image} {s t : State} {v : Arm64VReg} {k}
    (run : step im s (.memF .w64 true v .sp (.scaled k)) = some t) :
    word t.bytes (s.sp.toNat + k.toNat*8) = (s.v v).truncate 64 := by
  simp [step,guard,address,Option.bind_eq_some_iff,State.read,Arm64Width.bits] at run
  obtain ⟨_,_,⟨_,rfl⟩,rfl⟩ := run
  exact word_store s _ _

theorem load_payload {im : Image} {s t : State} {v : Arm64VReg} {k}
    (run : step im s (.memF .w64 false v .sp (.scaled k)) = some t) :
    (t.v v).truncate 64 = word s.bytes (s.sp.toNat + k.toNat*8) := by
  simp [step,guard,address,Option.bind_eq_some_iff,State.read,Arm64Width.bits] at run
  obtain ⟨_,_,⟨_,rfl⟩,rfl⟩ := run
  simp [State.putV,State.load,word]

end MallowCert.Arm64.Cold
