import CodexAIGCTatePolarizationPositivity

/-! The real Weil form in Definition 2.9(bis) is the restriction of the
genuine positive Hermitian form. Its symmetry and positive definiteness
are consequences of the original polarization. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.TateComplexLattice
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]

def realWeilForm (H : CoefficientHodgeStructure R V) (Q : LinearMap.BilinForm R V)
    (x y : ℝ ⊗[R] V) : ℝ :=
  Q.baseChange ℝ (H.realHodge.realWeilEquiv x) y

omit [Algebra R ℂ] [IsScalarTower R ℝ ℂ] in
theorem realifiedHermitian_tmul_one (H : CoefficientHodgeStructure R V)
    (Q : LinearMap.BilinForm R V) (x y : ℝ ⊗[R] V) :
    CoefficientPolarization.realifiedHermitian H Q
      ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) = (realWeilForm H Q x y : ℂ) := by
  simp [CoefficientPolarization.realifiedHermitian, realWeilForm,
    LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]

theorem realWeilForm_symmetric {H : CoefficientHodgeStructure R V} {k : ℤ}
    {hk : H.IsWeight k} (P : CoefficientPolarization H k hk) (x y : ℝ ⊗[R] V) :
    realWeilForm H P.form x y = realWeilForm H P.form y x := by
  apply Complex.ofReal_injective
  have h := P.realifiedHermitian_positive.1
    ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)
  simpa only [realifiedHermitian_tmul_one, Complex.star_def, Complex.conj_ofReal] using h

theorem realWeilForm_positive {H : CoefficientHodgeStructure R V} {k : ℤ}
    {hk : H.IsWeight k} (P : CoefficientPolarization H k hk)
    (x : ℝ ⊗[R] V) (hx : x ≠ 0) : 0 < realWeilForm H P.form x x := by
  have ht : ((1 : ℂ) ⊗ₜ[ℝ] x) ≠ 0 := by
    intro hz
    apply hx
    apply Module.Flat.tensorProduct_mk_injective (R := ℝ) (M := ℝ ⊗[R] V) (S := ℂ)
    simpa using hz
  have h := P.realifiedHermitian_positive.2 ((1 : ℂ) ⊗ₜ[ℝ] x) ht
  simpa only [realifiedHermitian_tmul_one, Complex.ofReal_re] using h

theorem normalizedWeilForm_real {H : CoefficientHodgeStructure R V}
    (hR : Function.Injective (algebraMap R ℂ)) (k : ℤ)
    (Q : LinearMap.BilinForm R V) (x y : ℝ ⊗[R] V) :
    normalizedWeilForm (H := H) (k := k) hR Q
      (CoefficientRealification.complexEquiv ((1 : ℂ) ⊗ₜ[ℝ] x))
      (CoefficientRealification.complexEquiv ((1 : ℂ) ⊗ₜ[ℝ] y)) =
        (realWeilForm H Q x y : ℂ) := by
  rw [normalizedWeilForm_eq, ← CoefficientPolarization.realifiedHermitian_eq,
    realifiedHermitian_tmul_one]

end CodexAIGC.MixedHodge.TateComplexLattice
