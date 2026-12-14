import CodexAIGCRealBilinearHermitianComplexification
import CodexAIGCCoefficientHermitianRealification

/-! The actual real Weil bilinear form complexifies to the actual Weil
Hermitian form. Symmetric real positive definiteness consequently implies
Hermitian positive definiteness on the original native complexification. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientPolarization
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]

def realWeilBilinear (H : CoefficientHodgeStructure R V)
    (Q : LinearMap.BilinForm R V) : LinearMap.BilinForm ℝ (ℝ ⊗[R] V) :=
  (Q.baseChange ℝ).compl₁₂ H.realHodge.realWeilEquiv.toLinearMap LinearMap.id

omit [Algebra R ℂ] [IsScalarTower R ℝ ℂ] in
theorem realWeilBilinear_complexification (H : CoefficientHodgeStructure R V)
    (Q : LinearMap.BilinForm R V) (x y : ℂ ⊗[ℝ] (ℝ ⊗[R] V)) :
    RealBilinearComplexification.hermitian (realWeilBilinear H Q) x y =
      realifiedHermitian H Q x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp [RealBilinearComplexification.hermitian, realifiedHermitian]
  | add x z hx hz =>
      simp only [RealBilinearComplexification.hermitian, realifiedHermitian,
        map_add, LinearMap.add_apply] at hx hz ⊢
      rw [hx, hz]
  | tmul a v =>
      induction y using TensorProduct.induction_on with
      | zero => simp [RealBilinearComplexification.hermitian, realifiedHermitian]
      | add y z hy hz =>
          simp only [RealBilinearComplexification.hermitian, realifiedHermitian,
            map_add] at hy hz ⊢
          rw [hy, hz]
      | tmul b w =>
          simp [RealBilinearComplexification.hermitian, realifiedHermitian,
            realWeilBilinear, LinearMap.BilinForm.baseChange_tmul]

theorem coefficient_positive_of_real (H : CoefficientHodgeStructure R V)
    (Q : LinearMap.BilinForm R V)
    (hs : ∀ x y, realWeilBilinear H Q x y = realWeilBilinear H Q y x)
    (hp : ∀ x : ℝ ⊗[R] V, x ≠ 0 → 0 < realWeilBilinear H Q x x) :
    IsPositiveHermitian (coefficientWeilHermitian H Q) := by
  have hreal : IsPositiveHermitian (realifiedHermitian H Q) := by
    have he : RealBilinearComplexification.hermitian (realWeilBilinear H Q) =
        realifiedHermitian H Q := by
      funext x y
      exact realWeilBilinear_complexification H Q x y
    rw [← he]
    exact RealBilinearComplexification.hermitian_positive _ hs hp
  constructor
  · intro x y
    have h := hreal.1 (CoefficientRealification.complexEquiv.symm x)
      (CoefficientRealification.complexEquiv.symm y)
    simpa only [realifiedHermitian_eq, LinearEquiv.apply_symm_apply] using h
  · intro x hx
    have hnx : CoefficientRealification.complexEquiv.symm x ≠ 0 := by
      intro hz
      apply hx
      have h := congrArg CoefficientRealification.complexEquiv hz
      simpa only [LinearEquiv.apply_symm_apply, map_zero] using h
    have h := hreal.2 (CoefficientRealification.complexEquiv.symm x) hnx
    simpa only [realifiedHermitian_eq, LinearEquiv.apply_symm_apply] using h

end CodexAIGC.MixedHodge.CoefficientPolarization
