import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Data.Fin.Tuple.Basic

/-! The actual interior contraction as a finite alternating deletion sum.
Genuine contraction over any field; prepared and uncompiled. -/
noncomputable section
namespace CodexAIGC.MixedHodge.FieldExteriorContraction
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

def contraction (f : Module.Dual K M) : Module.End K (ExteriorAlgebra K M) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K M)) f

omit [Field K] [AddCommGroup M] [Module K M] in
private theorem removeNth_succ_cons {k : ℕ} (i : Fin (k + 1))
    (v : Fin (k + 2) → M) :
    i.succ.removeNth v = Fin.cons (v 0) (i.removeNth (Fin.tail v)) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fin.removeNth]
  · simp [Fin.removeNth, Fin.tail, Fin.succ_succAbove_succ]

theorem contraction_ιMulti_cofactor (f : Module.Dual K M) (k : ℕ)
    (v : Fin (k + 1) → M) :
    contraction f (ExteriorAlgebra.ιMulti K (k + 1) v) =
      ∑ i : Fin (k + 1), ((-1 : K) ^ i.val * f (v i)) •
        ExteriorAlgebra.ιMulti K k (i.removeNth v) := by
  induction k with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
      mul_one, contraction, CliffordAlgebra.contractLeft_ι]
    simp [Algebra.algebraMap_eq_smul_one]
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    change CliffordAlgebra.contractLeft f
      (ExteriorAlgebra.ι K (v 0) * ExteriorAlgebra.ιMulti K (k + 1) (Fin.tail v)) = _
    rw [CliffordAlgebra.contractLeft_ι_mul]
    change f (v 0) • ExteriorAlgebra.ιMulti K (k + 1) (Fin.tail v) -
      ExteriorAlgebra.ι K (v 0) *
        contraction f (ExteriorAlgebra.ιMulti K (k + 1) (Fin.tail v)) = _
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [ih]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.removeNth_zero,
      removeNth_succ_cons, ExteriorAlgebra.ιMulti_succ_apply,
      Fin.cons_zero, Fin.val_succ, pow_succ]
    simp only [Finset.mul_sum, mul_smul_comm, sub_eq_add_neg]
    simp [Matrix.vecTail, Fin.tail, Function.comp_def, Fin.cons_succ, neg_mul, neg_smul, Finset.sum_neg_distrib]

end CodexAIGC.MixedHodge.FieldExteriorContraction