import CodexAIGCCoefficientHodgeMorphisms
import CodexAIGCRealHodgeHom

/-! Prepared, unverified actual coefficient-linear transport and exact
complex Hodge-step formula. This is a canonical scalar dictionary statement,
not an assumed compatibility between real and complex filtrations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientHodgeStructure
variable {R V U : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

def transportAlong (H : CoefficientHodgeStructure R V) (e : V ≃ₗ[R] U) :
    CoefficientHodgeStructure R U where
  realHodge := H.realHodge.transport (e.baseChange R ℝ)

theorem transportAlong_hodge_step (H : CoefficientHodgeStructure R V)
    (e : V ≃ₗ[R] U) (p : ℤ) :
    (H.transportAlong e).hodge.step p =
      (H.hodge.step p).map (e.baseChange R ℂ).toLinearMap := by
  change ((H.realHodge.transport (e.baseChange R ℝ)).hodge.step p).comap
    CoefficientRealification.complexEquiv.symm.toLinearMap = _
  rw [RealHodgeStructure.transport_hodge_step]
  rw [show (e.baseChange R ℝ).toLinearMap.baseChange ℂ =
    ((e.baseChange R ℝ).baseChange ℝ ℂ).toLinearMap from rfl]
  rw [Submodule.map_equiv_eq_comap_symm,Submodule.map_equiv_eq_comap_symm]
  ext x
  change ((e.baseChange R ℝ).baseChange ℝ ℂ).symm
      (CoefficientRealification.complexEquiv.symm x) ∈ H.realHodge.hodge.step p ↔
    CoefficientRealification.complexEquiv.symm ((e.baseChange R ℂ).symm x) ∈
      H.realHodge.hodge.step p
  have ht := CoefficientRealification.complexEquiv_symm_naturality e.symm.toLinearMap x
  change CoefficientRealification.complexEquiv.symm ((e.baseChange R ℂ).symm x) =
    ((e.baseChange R ℝ).baseChange ℝ ℂ).symm
      (CoefficientRealification.complexEquiv.symm x) at ht
  rw [ht]

end CodexAIGC.MixedHodge.CoefficientHodgeStructure