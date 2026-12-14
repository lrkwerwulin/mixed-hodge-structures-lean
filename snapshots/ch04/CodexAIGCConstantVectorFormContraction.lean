import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry

noncomputable section
set_option autoImplicit false

open ContinuousAlternatingMap
open scoped BigOperators

namespace CodexAIGC.ConstantVectorFormContraction

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

def contraction (v : E) : (E [⋀^Fin (p+1)]→L[ℝ] F) →L[ℝ] E [⋀^Fin p]→L[ℝ] F :=
  (ContinuousLinearMap.apply ℝ _ v).comp curryLeftLI.toContinuousLinearMap

@[simp]
theorem contraction_apply (v : E) (a : E [⋀^Fin (p+1)]→L[ℝ] F) (w : Fin p → E) :
    contraction v a w = a (Fin.cons v w) := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem remove_succ_cons (v : E) (w : Fin (p+1) → E) (j : Fin (p+1)) :
    j.succ.removeNth (Fin.cons (α := fun _ => E) v w) =
      Fin.cons (α := fun _ => E) v (j.removeNth w) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Fin.removeNth]
  · simp [Fin.removeNth,Fin.succ_succAbove_succ]

private theorem fderiv_value {q : ℕ} {ω : E → E [⋀^Fin q]→L[ℝ] F} {x : E}
    (hω : DifferentiableAt ℝ ω x) (w : Fin q → E) (v : E) :
    fderiv ℝ (fun y => ω y w) x v = fderiv ℝ ω x v w := by
  let L := ContinuousAlternatingMap.apply ℝ E F w
  exact congrArg (fun D : E →L[ℝ] F => D v) (L.hasFDerivAt.comp x hω.hasFDerivAt).fderiv

/-- Cartan's formula in a constant direction on an actual real chart. -/
theorem extDeriv_contraction {ω : E → E [⋀^Fin (p+1)]→L[ℝ] F} {x : E}
    (hω : DifferentiableAt ℝ ω x) (v : E) :
    extDeriv (fun y => contraction v (ω y)) x + contraction v (extDeriv ω x) =
      fderiv ℝ ω x v := by
  ext w
  have hD := (contraction (p := p) v).differentiableAt.comp x hω
  simp only [ContinuousAlternatingMap.add_apply,contraction_apply]
  rw [extDeriv_apply (show DifferentiableAt ℝ (fun y => contraction v (ω y)) x from hD)]
  simp only [contraction_apply]
  have hDω := extDeriv_apply hω (Fin.cons (α := fun _ => E) v w)
  rw [Fin.sum_univ_succ] at hDω
  have hzero : (0 : Fin (p+2)).removeNth (Fin.cons (α := fun _ => E) v w) = w := by
    funext j
    simp [Fin.removeNth]
  simp only [Fin.val_zero,pow_zero,one_smul,hzero,Fin.cons_zero,remove_succ_cons,
    Fin.cons_succ,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib] at hDω
  rw [hDω, fderiv_value hω w v]
  abel

#print axioms extDeriv_contraction

end CodexAIGC.ConstantVectorFormContraction