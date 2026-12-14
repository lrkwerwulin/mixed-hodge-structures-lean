import CodexAIGCSl2BookBasis
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Genuine Lie equivalences restrict to genuine weight-space equivalences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V T : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V]
  [AddCommGroup T] [Module ℝ T] [LieRingModule RealSl2 T] [LieModule ℝ RealSl2 T]

theorem lieMap_weight_mem (f : V →ₗ⁅ℝ,RealSl2⁆ T) (X : RealSl2) (μ : ℝ) {v : V}
    (hv : v∈(LieModule.toEnd ℝ RealSl2 V X).eigenspace μ) :
    f v∈(LieModule.toEnd ℝ RealSl2 T X).eigenspace μ := by
  apply Module.End.mem_eigenspace_iff.mpr
  have h := Module.End.mem_eigenspace_iff.mp hv
  change ⁅X,v⁆=μ • v at h
  change ⁅X,f v⁆=μ • f v
  rw [← f.map_lie,h,map_smul]

def lieEquivWeightEquiv (e : V ≃ₗ⁅ℝ,RealSl2⁆ T) (X : RealSl2) (μ : ℝ) :
    (LieModule.toEnd ℝ RealSl2 V X).eigenspace μ ≃ₗ[ℝ]
      (LieModule.toEnd ℝ RealSl2 T X).eigenspace μ where
  toFun v := ⟨e v,lieMap_weight_mem e.toLieModuleHom X μ v.property⟩
  invFun v := ⟨e.symm v,lieMap_weight_mem e.symm.toLieModuleHom X μ v.property⟩
  left_inv v := Subtype.ext (e.left_inv v)
  right_inv v := Subtype.ext (e.right_inv v)
  map_add' x y := Subtype.ext (e.map_add x y)
  map_smul' c v := Subtype.ext (e.map_smul c v)

@[simp] theorem lieEquivWeightEquiv_coe (e : V ≃ₗ⁅ℝ,RealSl2⁆ T) (X : RealSl2) (μ : ℝ)
    (v : (LieModule.toEnd ℝ RealSl2 V X).eigenspace μ) :
    (lieEquivWeightEquiv e X μ v : T)=e v := rfl

end CodexAIGC.MixedHodge.Sl2Lefschetz
