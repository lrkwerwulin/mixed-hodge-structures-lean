import CodexAIGCCoefficientFieldPolarization
import CodexAIGCCoefficientRealWeilFormBridge

/-! Full original coefficient polarizations from orthogonality inclusion
and positive Hermitian definiteness. Exact orthogonal complements are
derived on the actual realification, retaining original-module torsion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientPolarization
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]

private theorem real_neg_one_zpow_natAbs (k : ℤ) : (-1 : ℝ)^k = (-1 : ℝ)^k.natAbs := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
      simp only [zpow_negSucc, Int.natAbs_negSucc]
      rw [← inv_pow]
      norm_num

omit [Algebra R ℂ] [IsScalarTower R ℝ ℂ] [Module.Finite R V] in
theorem realified_form_parity_of (Q : LinearMap.BilinForm R V) (k : ℤ)
    (parity : ∀ x y, Q x y = (-1 : R)^k.natAbs * Q y x)
    (x y : ℝ ⊗[R] V) :
    Q.baseChange ℝ x y = (-1 : ℝ)^k * Q.baseChange ℝ y x := by
  rw [real_neg_one_zpow_natAbs]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul b w =>
          simp only [LinearMap.BilinForm.baseChange_tmul]
          rw [parity v w]
          simp only [map_mul, map_pow, map_neg, map_one, Algebra.smul_def]
          ring
      | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz, mul_add]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, mul_add]

theorem realified_orthogonal_le_of (H : CoefficientHodgeStructure R V)
    (Q : LinearMap.BilinForm R V) (k : ℤ)
    (ho : ∀ p, H.hodge.step (k-p+1) ≤ (H.hodge.step p).orthogonalBilin (Q.baseChange ℂ))
    (p : ℤ) : H.realHodge.hodge.step (k-p+1) ≤
      (H.realHodge.hodge.step p).orthogonalBilin ((Q.baseChange ℝ).baseChange ℂ) := by
  intro y hy x hx
  have hnx : CoefficientRealification.complexEquiv x ∈ H.hodge.step p := by
    change CoefficientRealification.complexEquiv.symm
      (CoefficientRealification.complexEquiv x) ∈ H.realHodge.hodge.step p
    simpa only [LinearEquiv.symm_apply_apply] using hx
  have hny : CoefficientRealification.complexEquiv y ∈ H.hodge.step (k-p+1) := by
    change CoefficientRealification.complexEquiv.symm
      (CoefficientRealification.complexEquiv y) ∈ H.realHodge.hodge.step (k-p+1)
    simpa only [LinearEquiv.symm_apply_apply] using hy
  have h := ho p hny (CoefficientRealification.complexEquiv x) hnx
  change Q.baseChange ℂ (CoefficientRealification.complexEquiv x)
    (CoefficientRealification.complexEquiv y) = 0 at h
  rwa [← CoefficientBilinearRealification.baseChange_trans] at h

theorem realified_positive_of (H : CoefficientHodgeStructure R V)
    (Q : LinearMap.BilinForm R V) (hp : IsPositiveHermitian (coefficientWeilHermitian H Q)) :
    IsPositiveHermitian (realifiedHermitian H Q) := by
  constructor
  · intro x y
    rw [realifiedHermitian_eq, realifiedHermitian_eq]
    exact hp.1 _ _
  · intro x hx
    rw [realifiedHermitian_eq]
    apply hp.2
    intro hz
    exact hx (CoefficientRealification.complexEquiv.injective (by simpa using hz))

def realifiedFieldOfPositiveOrthogonal (H : CoefficientHodgeStructure R V) (k : ℤ)
    (hk : H.IsWeight k) (Q : LinearMap.BilinForm R V)
    (parity : ∀ x y, Q x y = (-1 : R)^k.natAbs * Q y x)
    (ho : ∀ p, H.hodge.step (k-p+1) ≤ (H.hodge.step p).orthogonalBilin (Q.baseChange ℂ))
    (hp : IsPositiveHermitian (coefficientWeilHermitian H Q)) :
    FieldPolarization (H.realHodge.toPure k hk).toFieldPure :=
  FieldPolarization.ofPositiveOrthogonal _ (Q.baseChange ℝ)
    (realified_form_parity_of Q k parity)
    (by
      intro p
      change (H.realHodge.toPure k hk).hodge.step (k-p+1) ≤
        ((H.realHodge.toPure k hk).hodge.step p).orthogonalBilin ((Q.baseChange ℝ).baseChange ℂ)
      rw [RealHodgeStructure.toPure_hodge_step, RealHodgeStructure.toPure_hodge_step]
      exact realified_orthogonal_le_of H Q k ho p)
    (by
      have he : fieldWeilHermitian (H.realHodge.toPure k hk).toFieldPure (Q.baseChange ℝ) =
          realifiedHermitian H Q := by
        funext x y
        unfold fieldWeilHermitian realifiedHermitian
        rw [RealHodgeStructure.toFieldPure_weilOperator, RealFieldPureBridge.conjugation_eq]
      rw [he]
      exact realified_positive_of H Q hp)

theorem hodge_orthogonal_eq_of_positive (H : CoefficientHodgeStructure R V) (k : ℤ)
    (hk : H.IsWeight k) (Q : LinearMap.BilinForm R V)
    (parity : ∀ x y, Q x y = (-1 : R)^k.natAbs * Q y x)
    (ho : ∀ p, H.hodge.step (k-p+1) ≤ (H.hodge.step p).orthogonalBilin (Q.baseChange ℂ))
    (hp : IsPositiveHermitian (coefficientWeilHermitian H Q)) (p : ℤ) :
    (H.hodge.step p).orthogonalBilin (Q.baseChange ℂ) = H.hodge.step (k-p+1) := by
  change ((H.realHodge.hodge.step p).comap CoefficientRealification.complexEquiv.symm.toLinearMap).orthogonalBilin (Q.baseChange ℂ) =
      (H.realHodge.hodge.step (k-p+1)).comap CoefficientRealification.complexEquiv.symm.toLinearMap
  rw [BilinearOrthogonalTransport.orthogonal_comap CoefficientRealification.complexEquiv.symm
    (Q.baseChange ℂ) ((Q.baseChange ℝ).baseChange ℂ) (by
      intro x y
      simpa only [LinearEquiv.apply_symm_apply] using
        (CoefficientBilinearRealification.baseChange_trans Q
          (CoefficientRealification.complexEquiv.symm x)
          (CoefficientRealification.complexEquiv.symm y)).symm)]
  congr 1
  have h := (realifiedFieldOfPositiveOrthogonal H k hk Q parity ho hp).hodge_orthogonal p
  change ((H.realHodge.toPure k hk).hodge.step p).orthogonalBilin
    ((Q.baseChange ℝ).baseChange ℂ) = (H.realHodge.toPure k hk).hodge.step (k-p+1) at h
  simpa only [RealHodgeStructure.toPure_hodge_step] using h

def ofPositiveOrthogonal (H : CoefficientHodgeStructure R V) (k : ℤ) (hk : H.IsWeight k)
    (Q : LinearMap.BilinForm R V)
    (parity : ∀ x y, Q x y = (-1 : R)^k.natAbs * Q y x)
    (ho : ∀ p, H.hodge.step (k-p+1) ≤ (H.hodge.step p).orthogonalBilin (Q.baseChange ℂ))
    (hp : IsPositiveHermitian (coefficientWeilHermitian H Q)) : CoefficientPolarization H k hk where
  form := Q
  parity_symmetry := parity
  hodge_orthogonal := hodge_orthogonal_eq_of_positive H k hk Q parity ho hp
  positive_hermitian := hp

end CodexAIGC.MixedHodge.CoefficientPolarization
