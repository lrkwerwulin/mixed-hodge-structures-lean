import CodexAIGCCoefficientWeilComparison
import CodexAIGCCoefficientBilinearRealification
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientPolarization
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]

/-- The genuine realification of the original form and derived Weil operator. -/
def realifiedHermitian (H : CoefficientHodgeStructure R V) (Q : LinearMap.BilinForm R V)
    (x y : ℂ ⊗[ℝ] (ℝ ⊗[R] V)) : ℂ :=
  (Q.baseChange ℝ).baseChange ℂ
    ((H.realHodge.realWeilEquiv.toLinearMap.baseChange ℂ) x) (RealComplexification.conj y)

theorem realifiedHermitian_eq (H : CoefficientHodgeStructure R V) (Q : LinearMap.BilinForm R V)
    (x y : ℂ ⊗[ℝ] (ℝ ⊗[R] V)) :
    realifiedHermitian H Q x y = coefficientWeilHermitian H Q
      (CoefficientRealification.complexEquiv x) (CoefficientRealification.complexEquiv y) := by
  unfold realifiedHermitian coefficientWeilHermitian
  rw [CoefficientBilinearRealification.baseChange_trans,H.weilEquiv_realification,
    CoefficientRealification.complexEquiv_conj]

 theorem realifiedHermitian_positive {H : CoefficientHodgeStructure R V} {k : ℤ}
    {hk : H.IsWeight k} (P : CoefficientPolarization H k hk) :
    IsPositiveHermitian (realifiedHermitian H P.form) := by
  constructor
  · intro x y
    rw [realifiedHermitian_eq,realifiedHermitian_eq]
    exact P.positive_hermitian.1 _ _
  · intro x hx
    rw [realifiedHermitian_eq]
    apply P.positive_hermitian.2
    intro h
    exact hx (CoefficientRealification.complexEquiv.injective (by simpa using h))
end CodexAIGC.MixedHodge.CoefficientPolarization