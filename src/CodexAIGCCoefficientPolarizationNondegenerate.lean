import CodexAIGCCoefficientPolarization
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientPolarization
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]
  {H : CoefficientHodgeStructure R V} {k : ℤ} {hk : H.IsWeight k}
theorem complexForm_separatingRight (P : CoefficientPolarization H k hk) :
    (P.form.baseChange ℂ).SeparatingRight := by
  intro y hy
  by_contra hn
  let z := CoefficientRealification.conj y
  have hz : z ≠ 0 := by
    intro hzero
    have he := CoefficientRealification.conj_conj y
    change CoefficientRealification.conj z = y at he
    rw [hzero,map_zero] at he
    exact hn he.symm
  have hv : coefficientWeilHermitian H P.form z z = 0 := by
    unfold coefficientWeilHermitian
    change P.form.baseChange ℂ (H.weilEquiv z)
      (CoefficientRealification.conj (CoefficientRealification.conj y)) = 0
    rw [CoefficientRealification.conj_conj]
    exact hy _
  have hp := P.positive_hermitian.2 z hz
  rw [hv] at hp
  simp at hp
/-- Positivity makes the actual complexified form nondegenerate. It does not imply
an integral perfect pairing or injectivity on the original module. -/
theorem complexForm_nondegenerate (P : CoefficientPolarization H k hk) :
    (P.form.baseChange ℂ).Nondegenerate :=
  ⟨P.complexForm_separatingLeft,P.complexForm_separatingRight⟩
theorem radical_complexifies_to_zero (P : CoefficientPolarization H k hk) (v : V)
    (hv : ∀ w : V, P.form v w = 0) : (1 : ℂ) ⊗ₜ[R] v = 0 := by
  apply P.complexForm_separatingLeft
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul z w => simp [hv w]
  | add y z hy hz => simp only [map_add,hy,hz,add_zero]
end CodexAIGC.MixedHodge.CoefficientPolarization