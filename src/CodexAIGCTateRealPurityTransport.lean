import CodexAIGCNativeFilteredTateReindex
import CodexAIGCRealHodgeSubquotients
import CodexAIGCCoefficientRealification

/-! Prepared, unverified: pure opposed filtrations transport only through
actual real scalar extension. Conjugation compatibility is derived from the
real/coefficient linear map, never assumed for an arbitrary C-linear iso.
Period multiplication is handled separately by complex-subspace invariance. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {V U : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup U] [Module ℝ U]

theorem isRealPure_comap_realEquiv (e : V ≃ₗ[ℝ] U)
    (F : DecreasingFiltration ℂ (RealComplexification.Carrier U))
    (k : ℤ) (h : IsRealPure k F) :
    IsRealPure k (F.comap (e.toLinearMap.baseChange ℂ)
      (e.baseChange ℝ ℂ V U).injective) := by
  intro p
  change IsCompl ((F.step p).comap (e.toLinearMap.baseChange ℂ))
    (RealComplexification.conjSubmodule
      ((F.step (k-p+1)).comap (e.toLinearMap.baseChange ℂ)))
  rw [real_conjSubmodule_comap_baseChange]
  exact (Submodule.orderIsoMapComap (e.baseChange ℝ ℂ V U)).symm.isCompl_iff.mp (h p)

namespace CoefficientTatePurity
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

theorem realBasis_complex_naturality (e : A ≃ₗ[K] B)
    (x : RealComplexification.Carrier (ℝ ⊗[K] A)) :
    CoefficientRealification.complexEquiv ((e.toLinearMap.baseChange ℝ).baseChange ℂ x) =
      e.toLinearMap.baseChange ℂ (CoefficientRealification.complexEquiv x) :=
  CoefficientRealification.complexEquiv_naturality e.toLinearMap x

theorem actualBasis_conjugation (e : A ≃ₗ[K] B) (x : ℂ ⊗[K] A) :
    e.toLinearMap.baseChange ℂ (CoefficientRealification.conj x) =
      CoefficientRealification.conj (e.toLinearMap.baseChange ℂ x) :=
  CoefficientRealification.baseChange_conj e.toLinearMap x

omit [Algebra K ℂ] [IsScalarTower K ℝ ℂ] in
theorem isRealPure_comap_coefficientEquiv (e : A ≃ₗ[K] B)
    (F : DecreasingFiltration ℂ (RealComplexification.Carrier (ℝ ⊗[K] B)))
    (k : ℤ) (h : IsRealPure k F) :
    IsRealPure k (F.comap ((e.toLinearMap.baseChange ℝ).baseChange ℂ)
      (((e.baseChange K ℝ A B).baseChange ℝ ℂ _ _).injective)) :=
  isRealPure_comap_realEquiv (e.baseChange K ℝ A B) F k h

end CoefficientTatePurity
end CodexAIGC.MixedHodge