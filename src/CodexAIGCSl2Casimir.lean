import CodexAIGCSl2Nilpotency

/-! The actual Casimir operator and its action on primitive vectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def casimir (H E F : Module.End ℝ V) : Module.End ℝ V :=
  H*H+(2:ℝ) • H+(4:ℝ) • (F*E)

theorem cartan_casimir_lie (H E F : Module.End ℝ V)
    (he : ⁅H,E⁆=(2:ℝ) • E) (hf : ⁅H,F⁆=(-2:ℝ) • F) :
    ⁅H,casimir H E F⁆=0 := by
  simp only [casimir,lie_add,lie_smul,commutator_mul,lie_self,he,hf,
    smul_mul_assoc,mul_smul_comm,zero_mul,mul_zero,add_zero,zero_add,smul_zero]
  module

theorem raising_casimir_lie (H E F : Module.End ℝ V)
    (hef : ⁅E,F⁆=H) (he : ⁅H,E⁆=(2:ℝ) • E) :
    ⁅E,casimir H E F⁆=0 := by
  have eh : ⁅E,H⁆=(-2:ℝ) • E := by rw [← lie_skew,he]; module
  have hh : H*E-E*H=(2:ℝ) • E := he
  simp only [casimir,lie_add,lie_smul,commutator_mul,eh,hef,lie_self,
    smul_mul_assoc,mul_smul_comm,mul_zero,add_zero]
  calc
    (-2:ℝ) • (E*H) + (-2:ℝ) • (H*E) + (2:ℝ) • ((-2:ℝ) • E) +
        (4:ℝ) • (H*E) = (2:ℝ) • (H*E-E*H)-(4:ℝ) • E := by module
    _ = 0 := by rw [hh]; module

theorem lowering_casimir_lie (H E F : Module.End ℝ V)
    (hef : ⁅E,F⁆=H) (hf : ⁅H,F⁆=(-2:ℝ) • F) :
    ⁅F,casimir H E F⁆=0 := by
  have fh : ⁅F,H⁆=(2:ℝ) • F := by rw [← lie_skew,hf]; module
  have fe : ⁅F,E⁆=-H := by rw [← lie_skew,hef]
  have hh : H*F-F*H=(-2:ℝ) • F := hf
  simp only [casimir,lie_add,lie_smul,commutator_mul,fh,fe,lie_self,
    smul_mul_assoc,mul_smul_comm,zero_mul,zero_add,mul_neg]
  calc
    (2:ℝ) • (F*H) + (2:ℝ) • (H*F) + (2:ℝ) • ((2:ℝ) • F) +
        (4:ℝ) • (-(F*H)) = (2:ℝ) • (H*F-F*H)+(4:ℝ) • F := by module
    _ = 0 := by rw [hh]; module

theorem casimir_primitive_apply (H E F : Module.End ℝ V) (v : V) (m : ℝ)
    (he : E v=0) (hh : H v=m • v) :
    casimir H E F v=(m*(m+2)) • v := by
  simp only [casimir,LinearMap.add_apply,LinearMap.smul_apply,
    Module.End.mul_apply,he,map_zero,smul_zero,add_zero,hh,map_smul,smul_smul]
  module

end CodexAIGC.MixedHodge.Sl2Lefschetz
