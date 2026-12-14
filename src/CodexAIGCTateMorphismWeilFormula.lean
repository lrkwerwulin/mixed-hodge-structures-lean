import CodexAIGCTatePolarizationBis

/-! Literal formula (II-9) for an arbitrary actual Tate-valued Hodge
morphism. The coefficient-extracted real Weil form used in the equivalent
definition is exactly the literal period-normalized source expression;
this equality is derived, without positivity or orthogonality assumptions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.TateComplexLattice
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  (hR : Function.Injective (algebraMap R ℂ)) (k : ℤ)
  {H : CoefficientHodgeStructure R V}

def complexMorphismPairing
    (S : CoefficientHodgeMorphism (H.tensor H) (hodge R (-k)))
    (x y : ℂ ⊗[R] V) : ℂ :=
  complexEvaluationEquiv R (-k) hR
    (S.linear.baseChange ℂ (CoefficientTensor.complexEquiv.symm (x ⊗ₜ[ℂ] y)))

omit [IsScalarTower R ℝ ℂ] in
theorem complexMorphismPairing_eq
    (S : CoefficientHodgeMorphism (H.tensor H) (hodge R (-k)))
    (x y : ℂ ⊗[R] V) :
    complexMorphismPairing hR k S x y =
      period (-k) * (coefficientFormOfMorphism hR k S).baseChange ℂ x y := by
  unfold complexMorphismPairing
  rw [← normalizedTensorMap_coefficientForm hR k S]
  rw [normalizedTensorMap_complex]
  simp only [LinearEquiv.apply_symm_apply, TensorProduct.lift.tmul]

def morphismWeilForm
    (S : CoefficientHodgeMorphism (H.tensor H) (hodge R (-k)))
    (x y : ℂ ⊗[R] V) : ℂ :=
  period k * complexMorphismPairing hR k S (H.weilEquiv x)
    (CoefficientRealification.conj y)

theorem morphismWeilForm_eq
    (S : CoefficientHodgeMorphism (H.tensor H) (hodge R (-k)))
    (x y : ℂ ⊗[R] V) :
    morphismWeilForm hR k S x y =
      coefficientWeilHermitian H (coefficientFormOfMorphism hR k S) x y := by
  unfold morphismWeilForm
  rw [complexMorphismPairing_eq, ← mul_assoc, period_mul_neg, one_mul]
  rfl

theorem morphismWeilForm_real
    (S : CoefficientHodgeMorphism (H.tensor H) (hodge R (-k)))
    (x y : ℝ ⊗[R] V) :
    morphismWeilForm hR k S
      (CoefficientRealification.complexEquiv ((1 : ℂ) ⊗ₜ[ℝ] x))
      (CoefficientRealification.complexEquiv ((1 : ℂ) ⊗ₜ[ℝ] y)) =
      (CoefficientPolarization.realWeilBilinear H (coefficientFormOfMorphism hR k S) x y : ℂ) := by
  rw [morphismWeilForm_eq, ← CoefficientPolarization.realifiedHermitian_eq,
    realifiedHermitian_tmul_one]
  rfl

/-- On the actual realification the conjugation is identity, so this is
literally the source period times S(Cu,v), with no conjugation of v. -/
theorem morphismSourceRealWeilForm_eq
    (S : CoefficientHodgeMorphism (H.tensor H) (hodge R (-k)))
    (x y : ℝ ⊗[R] V) :
    period k * complexMorphismPairing hR k S
      (H.weilEquiv (CoefficientRealification.complexEquiv ((1 : ℂ) ⊗ₜ[ℝ] x)))
      (CoefficientRealification.complexEquiv ((1 : ℂ) ⊗ₜ[ℝ] y)) =
      (CoefficientPolarization.realWeilBilinear H (coefficientFormOfMorphism hR k S) x y : ℂ) := by
  have hc : CoefficientRealification.conj
      (CoefficientRealification.complexEquiv ((1 : ℂ) ⊗ₜ[ℝ] y)) =
      CoefficientRealification.complexEquiv ((1 : ℂ) ⊗ₜ[ℝ] y) := by
    rw [← CoefficientRealification.complexEquiv_conj]
    simp only [RealComplexification.conj_tmul, star_one]
  simpa only [morphismWeilForm, hc] using morphismWeilForm_real hR k S x y

namespace PolarizationBis
variable {hR k}

theorem literal_source_form_positive (S : PolarizationBis hR H k)
    (x : ℝ ⊗[R] V) (hx : x ≠ 0) :
    0 < (period k * complexMorphismPairing hR k S.pairing
      (H.weilEquiv (CoefficientRealification.complexEquiv ((1 : ℂ) ⊗ₜ[ℝ] x)))
      (CoefficientRealification.complexEquiv ((1 : ℂ) ⊗ₜ[ℝ] x))).re := by
  rw [morphismSourceRealWeilForm_eq, Complex.ofReal_re]
  exact S.real_positive x hx

end PolarizationBis

end CodexAIGC.MixedHodge.TateComplexLattice
