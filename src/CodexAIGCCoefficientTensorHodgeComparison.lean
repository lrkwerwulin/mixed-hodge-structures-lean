import CodexAIGCCoefficientTensorScalarComparison
import CodexAIGCRealFieldTensorComparison
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientTensor
variable {R V U : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

/-- Original complex tensor carrier to the actual realified tensor carrier. -/
def realTensorComplexEquiv : ℂ ⊗[R] (V ⊗[R] U) ≃ₗ[ℂ]
    RealComplexification.Carrier ((ℝ ⊗[R] V) ⊗[ℝ] (ℝ ⊗[R] U)) :=
  CoefficientRealification.complexEquiv.symm.trans (realEquiv.baseChange ℝ ℂ _ _)

theorem hodge_step (H : CoefficientHodgeStructure R V) (G : CoefficientHodgeStructure R U)
    (p : ℤ) :
    (H.tensor G).hodge.step p = ((H.realHodge.tensor G.realHodge).hodge.step p).comap
      realTensorComplexEquiv.toLinearMap := by
  change (((H.realHodge.tensor G.realHodge).transport realEquiv.symm).hodge.step p).comap
    CoefficientRealification.complexEquiv.symm.toLinearMap = _
  rw [RealHodgeStructure.transport_hodge_step]
  ext x
  change CoefficientRealification.complexEquiv.symm x ∈
    ((H.realHodge.tensor G.realHodge).hodge.step p).map
      (realEquiv.symm.toLinearMap.baseChange ℂ) ↔ _
  rw [show realEquiv.symm.toLinearMap.baseChange ℂ =
    (realEquiv.baseChange ℝ ℂ _ _).symm.toLinearMap from rfl]
  rw [Submodule.map_equiv_eq_comap_symm]
  rfl
end CodexAIGC.MixedHodge.CoefficientTensor