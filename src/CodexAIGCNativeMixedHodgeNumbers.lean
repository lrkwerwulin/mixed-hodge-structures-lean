import CodexAIGCNativeCoefficientGradedComparison
import CodexAIGCFilteredGradedEquivalence

/-! Hodge numbers equal the dimensions of GrF GrW on the original
C tensor_R V carrier, including coefficient modules with torsion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeStructure
variable {R : Subring ℝ} {K : Type*} [Field K] [Algebra R K]
  [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [IsScalarTower R K ℂ]
  {e : K ≃ₐ[R] R ⊗[ℤ] ℚ}
  {V : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]

def nativeDoubleGradedEquiv (H : RationalizedCoefficientMixedHodgeStructure R K e V)
    (n p : ℤ) :
    GradedQuotient ((H.nativeGradedHodge n).step p)
      ((H.nativeGradedHodge n).step (p+1)) ≃ₗ[ℂ]
    GradedQuotient ((H.fieldHodge.gradedPure n).hodge.step p)
      ((H.fieldHodge.gradedPure n).hodge.step (p+1)) :=
  filteredGradedEquiv (H.nativeGradedHodge n) (H.fieldHodge.gradedPure n).hodge
    (H.nativeWeightGradedEquiv n) (H.nativeWeightGradedEquiv_filtration n) p

theorem hodgeNumber_eq_native_doubleGraded_finrank
    (H : RationalizedCoefficientMixedHodgeStructure R K e V) (p q : ℤ) :
    H.hodgeNumber p q = Module.finrank ℂ
      (GradedQuotient ((H.nativeGradedHodge (p+q)).step p)
        ((H.nativeGradedHodge (p+q)).step (p+1))) :=
  (H.fieldHodge.hodgeNumber_eq_graded_finrank p q).trans
    (H.nativeDoubleGradedEquiv (p+q) p).finrank_eq.symm

end CodexAIGC.MixedHodge.RationalizedCoefficientMixedHodgeStructure
