import CodexAIGCLogarithmicCoordinateFrame
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace CodexAIGC.LogarithmicCoordinateConeFormula

open CoordinateDivisionCoefficients LogarithmicCoordinateFrame

variable {d p : ℕ}

def coefficient (K : Finset (Fin d)) (ω : E d → Form d p)
    (J : Fin p → Fin d) (z : E d) : ℂ :=
  ω z (fun j => frame K (J j) z)

theorem coefficient_analytic (K : Finset (Fin d)) {ω : E d → Form d p}
    {z : E d} (hω : AnalyticAt ℂ ω z) (J : Fin p → Fin d) :
    AnalyticAt ℂ (coefficient K ω J) z := by
  let c (j : Fin p) (x : E d) := if J j ∈ K then x (J j) else 1
  let L : Form d p →L[ℂ] ℂ :=
    ContinuousAlternatingMap.apply ℂ (E d) ℂ (fun j => normal (J j))
  have hc (j : Fin p) : AnalyticAt ℂ (c j) z := by
    by_cases hj : J j ∈ K
    · have he : c j = fun x : E d => x (J j) := funext (fun x => if_pos hj)
      rw [he]
      exact (ContinuousLinearMap.proj (J j) : E d →L[ℂ] ℂ).analyticAt z
    · have he : c j = fun _ : E d => 1 := funext (fun x => if_neg hj)
      rw [he]
      exact analyticAt_const
  have hprod : AnalyticAt ℂ (fun x : E d => ∏ j : Fin p, c j x) z :=
    Finset.univ.analyticAt_fun_prod (fun j _ => hc j)
  have hL : AnalyticAt ℂ (fun x => L (ω x)) z := (L.analyticAt (ω z)).comp hω
  have he : coefficient K ω J = fun x => (∏ j : Fin p, c j x) * L (ω x) := by
    funext x
    simp only [coefficient,frame_eq_smul,ContinuousAlternatingMap.map_smul_univ,
      smul_eq_mul, L, ContinuousAlternatingMap.apply_apply,c]
  rw [he]
  exact hprod.mul hL

private theorem remove_succ_cons {α : Type} (i : α) (J : Fin (p+1) → α) (j : Fin (p+1)) :
    j.succ.removeNth (Fin.cons (α := fun _ => α) i J) =
      Fin.cons (α := fun _ => α) i (j.removeNth J) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Fin.removeNth]
  · simp [Fin.removeNth,Fin.succ_succAbove_succ]

set_option maxHeartbeats 1000000 in
/-- Placing the selected logarithmic variable first gives the normal
coefficient derivative followed by the negative of the tangential sum. -/
theorem exterior_cons (K : Finset (Fin d)) {ω : E d → Form d (p+1)}
    {z : E d} (hω : DifferentiableAt ℂ ω z) (i : Fin d) (J : Fin (p+1) → Fin d) :
    coefficient K (extDeriv ω) (Fin.cons i J) z =
      fderiv ℂ (coefficient K ω J) z (frame K i z) -
        ∑ j : Fin (p+1), ((-1 : ℤ)^j.val) •
          fderiv ℂ (coefficient K ω (Fin.cons i (j.removeNth J))) z (frame K (J j) z) := by
  let I : Fin ((p+1)+1) → Fin d := Fin.cons (α := fun _ => Fin d) i J
  have h := exterior_coefficient (d := d) (p := p+1) K (ω := ω) (z := z) hω I
  change coefficient K (extDeriv ω) I z =
    ∑ k : Fin ((p+1)+1), ((-1 : ℤ)^k.val) •
      fderiv ℂ (coefficient K ω (k.removeNth I)) z (frame K (I k) z) at h
  change coefficient K (extDeriv ω) I z = _
  rw [h, Fin.sum_univ_succ]
  dsimp only [I]
  have hzero : (0 : Fin (p+2)).removeNth (Fin.cons (α := fun _ => Fin d) i J) = J := by
    funext j
    simp [Fin.removeNth]
  simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.cons_zero]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [remove_succ_cons, Fin.cons_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

#print axioms coefficient_analytic
#print axioms exterior_cons

end CodexAIGC.LogarithmicCoordinateConeFormula
