import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A polynomial cubical parametrization of the standard simplex.
Its ordered coordinates make the upper zeroth face the zeroth simplex
face; other nondegenerate faces occur at the lower cubical endpoints. -/
noncomputable section
open scoped BigOperators ContDiff
open Set
namespace CodexAIGC.MixedHodge.SmoothSingular

def cubeSimplexPolynomial (n : ℕ) (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cases (∏ j, (1-x j))
    (fun i => x i * ∏ j ∈ Finset.univ.filter (fun j => i < j), (1-x j))

theorem cubeSimplexPolynomial_sum (n : ℕ) (x : Fin n → ℝ) :
    ∑ i, cubeSimplexPolynomial n x i = 1 := by
  have hp : (∏ j : Fin n, (1-x j)) =
      1 - ∑ i : Fin n, x i * ∏ j ∈ Finset.univ.filter (fun j => i < j), (1-x j) := by
    have h := @Finset.prod_one_sub_ordered (OrderDual (Fin n)) ℝ
      inferInstance (OrderDual.instLinearOrder (Fin n)) Finset.univ x
    change (∏ j : Fin n, (1-x j)) =
      1 - ∑ i : Fin n, x i * ∏ j ∈ Finset.univ.filter (fun j => i < j), (1-x j) at h
    exact h
  rw [Fin.sum_univ_succ]
  simp only [cubeSimplexPolynomial,Fin.cases_zero,Fin.cases_succ]
  linarith

theorem cubeSimplexPolynomial_nonneg (n : ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (i : Fin (n+1)) :
    0 ≤ cubeSimplexPolynomial n x i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change 0 ≤ ∏ j : Fin n, (1-x j)
    exact Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hx j).2)
  · change 0 ≤ x j * ∏ k ∈ Finset.univ.filter (fun k => j < k), (1-x k)
    exact mul_nonneg (hx j).1
      (Finset.prod_nonneg (fun k _ => sub_nonneg.mpr (hx k).2))

theorem cubeSimplexPolynomial_mem (n : ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    cubeSimplexPolynomial n x ∈ stdSimplex ℝ (Fin (n+1)) :=
  ⟨cubeSimplexPolynomial_nonneg n x hx,cubeSimplexPolynomial_sum n x⟩

theorem cubeSimplexPolynomial_contDiff (n : ℕ) :
    ContDiff ℝ ∞ (cubeSimplexPolynomial n) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change ContDiff ℝ ∞ (fun x : Fin n → ℝ => ∏ j, (1-x j))
    exact contDiff_prod (fun j _ => contDiff_const.sub (contDiff_apply ℝ ℝ j))
  · change ContDiff ℝ ∞ (fun x : Fin n → ℝ =>
      x j * ∏ k ∈ Finset.univ.filter (fun k => j < k), (1-x k))
    exact (contDiff_apply ℝ ℝ j).mul
      (contDiff_prod (fun k _ => contDiff_const.sub (contDiff_apply ℝ ℝ k)))

end CodexAIGC.MixedHodge.SmoothSingular
