import CodexAIGCCoefficientPolarization
import CodexAIGCCoefficientHodgeTensor
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientHodgeStructure
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]

/-- The actual original-coefficient Weil operator is the derived component
character, rather than an additional compatibility assumption. -/
theorem weilEquiv_component (H : CoefficientHodgeStructure R V) (p q : ℤ)
    (v : H.component (p,q)) : H.weilEquiv v = Complex.I^(p-q) • (v : ℂ ⊗[R] V) := by
  let e := CoefficientRealification.complexEquiv (R:=R) (V:=V)
  have hv : e.symm v ∈ H.realHodge.component (p,q) := v.property
  have h := H.realHodge.realWeilEquiv_component p q ⟨e.symm v,hv⟩
  change e ((H.realHodge.realWeilEquiv.toLinearMap.baseChange ℂ) (e.symm v)) = _
  rw [h,map_smul,LinearEquiv.apply_symm_apply]

/-- Scalar comparison for the operator holds on every vector. -/
theorem weilEquiv_realification (H : CoefficientHodgeStructure R V)
    (x : ℂ ⊗[ℝ] (ℝ ⊗[R] V)) :
    H.weilEquiv (CoefficientRealification.complexEquiv x) =
      CoefficientRealification.complexEquiv
        ((H.realHodge.realWeilEquiv.toLinearMap.baseChange ℂ) x) := by
  simp only [weilEquiv,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl
end CodexAIGC.MixedHodge.CoefficientHodgeStructure