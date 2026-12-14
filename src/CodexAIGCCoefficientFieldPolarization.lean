import CodexAIGCCoefficientPolarizationRealOrthogonal
import CodexAIGCRealFieldWeilBridge
import CodexAIGCFieldPolarizationTensor
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientPolarization
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]

private theorem real_neg_one_zpow_natAbs (k : ℤ) : (-1:ℝ)^k = (-1:ℝ)^k.natAbs := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
    simp only [zpow_negSucc,Int.natAbs_negSucc]
    rw [← inv_pow]
    norm_num

 theorem realified_form_parity {H : CoefficientHodgeStructure R V} {k : ℤ}
    {hk : H.IsWeight k} (P : CoefficientPolarization H k hk)
    (x y : ℝ ⊗[R] V) :
    P.form.baseChange ℝ x y = (-1:ℝ)^k * P.form.baseChange ℝ y x := by
  rw [real_neg_one_zpow_natAbs]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b w =>
      simp only [LinearMap.BilinForm.baseChange_tmul]
      rw [P.parity_symmetry]
      simp only [map_mul,map_pow,map_neg,map_one,Algebra.smul_def]
      ring
    | add y z hy hz => simp only [map_add,LinearMap.add_apply,hy,hz,mul_add]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz,mul_add]

/-- Genuine field polarization of the actual realified original module. -/
def realifiedFieldPolarization {H : CoefficientHodgeStructure R V} {k : ℤ}
    {hk : H.IsWeight k} (P : CoefficientPolarization H k hk) :
    FieldPolarization (H.realHodge.toPure k hk).toFieldPure where
  form := P.form.baseChange ℝ
  parity_symmetry := P.realified_form_parity
  hodge_orthogonal := by
    intro p
    change ((H.realHodge.toPure k hk).hodge.step p).orthogonalBilin
      ((P.form.baseChange ℝ).baseChange ℂ) = (H.realHodge.toPure k hk).hodge.step (k-p+1)
    rw [RealHodgeStructure.toPure_hodge_step,RealHodgeStructure.toPure_hodge_step]
    exact P.realified_hodge_orthogonal p
  positive_hermitian := by
    have h := P.realifiedHermitian_positive
    change IsPositiveHermitian (fieldWeilHermitian _ _)
    have he : fieldWeilHermitian (H.realHodge.toPure k hk).toFieldPure
        (P.form.baseChange ℝ) = realifiedHermitian H P.form := by
      funext x y
      unfold fieldWeilHermitian realifiedHermitian
      rw [RealHodgeStructure.toFieldPure_weilOperator,RealFieldPureBridge.conjugation_eq]
    rw [he]
    exact h
end CodexAIGC.MixedHodge.CoefficientPolarization