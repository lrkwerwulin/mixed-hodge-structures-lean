import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! The pointwise alternating-sum identity underlying
radial Cartan homotopy. It is proved from the actual finite alternating sum;
no Cartan or homotopy identity is an assumption. -/
noncomputable section
namespace CodexAIGC.MixedHodge.RadialForms
open ContinuousAlternatingMap
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Genuine continuous linear insertion of a fixed vector into a form. -/
def insertionCLM (x : E) :
    (E [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] (E [⋀^Fin n]→L[ℝ] F) :=
  (curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := n)).toContinuousLinearMap.flip x

@[simp] lemma insertionCLM_apply (x : E) (η : E [⋀^Fin (n + 1)]→L[ℝ] F) :
    insertionCLM x η = η.curryLeft x := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma removeNth_cons_succ (x : E) (v : Fin (n + 1) → E)
    (i : Fin (n + 1)) :
    i.succ.removeNth (Matrix.vecCons x v) = Matrix.vecCons x (i.removeNth v) := by
  ext j
  cases j using Fin.cases with
  | zero => simp [Fin.removeNth]
  | succ j => simp [Fin.removeNth]

/-- Alternating the derivative of insertion, plus inserting into its
alternation, equals differentiation in the inserted direction. -/
lemma alternatize_insertion_add_insertion_alternatize
    (A : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) (x : E) :
    alternatizeUncurryFin ((insertionCLM x).comp A) +
      (alternatizeUncurryFin A).curryLeft x = A x := by
  ext v
  rw [ContinuousAlternatingMap.add_apply, alternatizeUncurryFin_apply,
    curryLeft_apply_apply, alternatizeUncurryFin_apply]
  conv_lhs => rhs; rw [Fin.sum_univ_succ]
  simp only [ContinuousLinearMap.comp_apply, insertionCLM_apply,
    curryLeft_apply_apply, Fin.val_zero, pow_zero, one_smul,
    Matrix.cons_val_zero, Fin.removeNth_zero,
    Matrix.cons_val_succ, removeNth_cons_succ, Fin.val_succ, pow_succ,
    mul_smul, neg_one_smul, smul_neg]
  rw [Finset.sum_neg_distrib]
  abel

end CodexAIGC.MixedHodge.RadialForms




