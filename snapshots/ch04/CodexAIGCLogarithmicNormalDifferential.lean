import CodexAIGCLogarithmicNormalNumerator

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace CodexAIGC.LogarithmicNormalDifferential

open AlternatingCoordinateExpansion ComplexAlternatingWedge LogarithmicFactorDerivative

variable {d q : ℕ} {ι : Type}

private theorem wedge_sum {k : ℕ} (I : Finset ι) (a : ι → Form d k) (b : Form d 1) :
    wedge (p := k) (q := 1) (∑ i ∈ I, a i) b = ∑ i ∈ I, wedge (a i) b := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext v
    simp [wedge_apply]
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi, wedge_add_left, ih]

/-- Grouping analytic coefficients with the same normal tuple commutes
with appending those logarithmic factors. -/
theorem append_sum (I : Finset ι) (a : ι → E d → Form d q) (z : E d) :
    ∀ (m : ℕ) (K : Fin m → Fin d),
      append (fun w => ∑ i ∈ I, a i w) m K z = ∑ i ∈ I, append (a i) m K z := by
  intro m
  induction m with
  | zero => intro K; rfl
  | succ m ih =>
    intro K
    let b := covector (K (Fin.last m)) z
    change wedge (p := q+m) (q := 1)
      (append (fun w => ∑ i ∈ I, a i w) m (Fin.init K) z) b =
        ∑ i ∈ I, wedge (p := q+m) (q := 1) (append (a i) m (Fin.init K) z) b
    rw [ih (Fin.init K), wedge_sum]

private theorem cast_sum {p r : ℕ} (hr : p = r) (I : Finset ι) (a : ι → Form d p) :
    cast (congrArg (Form d) hr) (∑ i ∈ I, a i) =
      ∑ i ∈ I, cast (congrArg (Form d) hr) (a i) := by
  subst r
  rfl

/-- Exterior differentiation of the analytic coefficients gives the exact
derivative of the sum of logarithmic normal wedges on the complement. -/
theorem exterior_sum {m : ℕ} (I : Finset ι) (K : ι → Fin m → Fin d)
    (a : ι → E d → Form d q) {z : E d} (ha : ∀ i ∈ I, AnalyticAt ℂ (a i) z)
    (hK : ∀ i ∈ I, ∀ j, z (K i j) ≠ 0) :
    cast (congrArg (Form d) (Nat.succ_add q m))
      (∑ i ∈ I, append (extDeriv (a i)) m (K i) z) =
        extDeriv (fun y => ∑ i ∈ I, append (a i) m (K i) y) z := by
  have hDiff (i : ι) (hi : i ∈ I) : DifferentiableAt ℂ (append (a i) m (K i)) z :=
    (LogarithmicFactorDerivative.analyticAt (ha i hi) m (K i) (hK i hi)).differentiableAt
  rw [cast_sum (Nat.succ_add q m) I (fun i => append (extDeriv (a i)) m (K i) z)]
  change _ = (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (E d) ℂ)
    (fderiv ℂ (fun y => ∑ i ∈ I, append (a i) m (K i) y) z)
  rw [fderiv_fun_sum hDiff, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact exterior (ha i hi) m (K i) (hK i hi)

#print axioms append_sum
#print axioms exterior_sum

end CodexAIGC.LogarithmicNormalDifferential
