import CodexAIGCCoefficientNonFiniteIdealKernel
import CodexAIGCRealSubringNonFiniteIdeal

/-! Actual counterexample to an unrestricted abelian-category claim for
finite original coefficient Hodge modules over all real subrings. The
objects, quotient morphism, real subring, and ideal are constructed from
definitions; kernel nonexistence is derived from its universal property. -/
noncomputable section
namespace CodexAIGC.MixedHodge.CoefficientNonFiniteIdealKernel
open CategoryTheory CategoryTheory.Limits

theorem exists_quotient_without_kernel :
    ∃ (R : Subring ℝ) (I : Ideal R), ¬ HasKernel (quotientMorphism I) := by
  obtain ⟨R, I, hI⟩ := PolynomialNonFiniteIdeal.exists_real_subring_nonfinite_ideal
  exact ⟨R, I, no_hasKernel I hI⟩

theorem exists_coefficient_category_not_abelian :
    ∃ R : Subring ℝ, ¬ Nonempty (Abelian (CoefficientHodgeCat.{0} R)) := by
  obtain ⟨R, I, hI⟩ := PolynomialNonFiniteIdeal.exists_real_subring_nonfinite_ideal
  exact ⟨R, not_abelian I hI⟩

end CodexAIGC.MixedHodge.CoefficientNonFiniteIdealKernel
