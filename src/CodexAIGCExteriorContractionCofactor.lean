import CodexAIGCExteriorContractionFormula
import Mathlib.Data.Fin.Tuple.Basic

/-! The actual interior contraction as a finite alternating deletion sum.
This supplies the cofactor side of the exterior-metric adjoint identity. -/
noncomputable section
namespace CodexAIGC.MixedHodge.ExteriorCreationContraction
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

omit [AddCommGroup M] [Module ℝ M] in
private theorem removeNth_succ_cons {k : ℕ} (i : Fin (k + 1))
    (v : Fin (k + 2) → M) :
    i.succ.removeNth v = Fin.cons (v 0) (i.removeNth (Fin.tail v)) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fin.removeNth]
  · simp [Fin.removeNth, Fin.tail, Fin.succ_succAbove_succ]

theorem contraction_ιMulti_cofactor (f : Module.Dual ℝ M) (k : ℕ)
    (v : Fin (k + 1) → M) :
    contraction f (ExteriorAlgebra.ιMulti ℝ (k + 1) v) =
      ∑ i : Fin (k + 1), ((-1 : ℝ) ^ i.val * f (v i)) •
        ExteriorAlgebra.ιMulti ℝ k (i.removeNth v) := by
  induction k with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
      mul_one, contraction, CliffordAlgebra.contractLeft_ι]
    simp [Algebra.algebraMap_eq_smul_one]
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    change CliffordAlgebra.contractLeft f
      (ExteriorAlgebra.ι ℝ (v 0) * ExteriorAlgebra.ιMulti ℝ (k + 1) (Fin.tail v)) = _
    rw [CliffordAlgebra.contractLeft_ι_mul]
    change f (v 0) • ExteriorAlgebra.ιMulti ℝ (k + 1) (Fin.tail v) -
      ExteriorAlgebra.ι ℝ (v 0) *
        contraction f (ExteriorAlgebra.ιMulti ℝ (k + 1) (Fin.tail v)) = _
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [ih]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.removeNth_zero,
      removeNth_succ_cons, ExteriorAlgebra.ιMulti_succ_apply,
      Fin.cons_zero, Fin.val_succ, pow_succ]
    simp only [Finset.mul_sum, mul_smul_comm, sub_eq_add_neg]
    simp [Matrix.vecTail, Fin.tail, Function.comp_def, Fin.cons_succ, neg_mul, neg_smul, Finset.sum_neg_distrib]

end CodexAIGC.MixedHodge.ExteriorCreationContraction