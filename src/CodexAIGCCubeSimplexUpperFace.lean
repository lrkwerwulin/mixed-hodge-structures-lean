import CodexAIGCCubeSimplexPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! If a noninitial cubical coordinate is one, the polynomial simplex
parametrization is independent of its initial coordinate. This is an
actual polynomial identity, preceding the derivative and alternation bridge. -/
noncomputable section
open scoped BigOperators
namespace CodexAIGC.MixedHodge.SmoothSingular

theorem cubeSimplexPolynomial_update_zero_of_one (n : ℕ)
    (x : Fin (n+1) → ℝ) (i : Fin (n+1)) (hi : (0 : Fin (n+1)) < i)
    (hxi : x i = 1) (a : ℝ) :
    cubeSimplexPolynomial (n+1) (Function.update x 0 a) =
      cubeSimplexPolynomial (n+1) x := by
  have hi0 : i ≠ 0 := ne_of_gt hi
  have hyi : Function.update x 0 a i = 1 := by simp [Function.update_of_ne hi0,hxi]
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · change (∏ l, (1-Function.update x 0 a l)) = ∏ l, (1-x l)
    have hxprod : (∏ l : Fin (n+1), (1-x l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hxi]; ring)
    have hyprod : (∏ l : Fin (n+1), (1-Function.update x 0 a l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hyi]; ring)
    rw [hxprod,hyprod]
  · change Function.update x 0 a j *
        (∏ l ∈ Finset.univ.filter (fun l => j < l), (1-Function.update x 0 a l)) =
      x j * ∏ l ∈ Finset.univ.filter (fun l => j < l), (1-x l)
    by_cases hj : j < i
    · have hmem : i ∈ Finset.univ.filter (fun l => j < l) := by simp [hj]
      have hxprod : (∏ l ∈ Finset.univ.filter (fun l => j < l), (1-x l)) = 0 :=
        Finset.prod_eq_zero hmem (by rw [hxi]; ring)
      have hyprod : (∏ l ∈ Finset.univ.filter (fun l => j < l),
          (1-Function.update x 0 a l)) = 0 :=
        Finset.prod_eq_zero hmem (by rw [hyi]; ring)
      rw [hxprod,hyprod]
      simp
    · have hjpos : (0 : Fin (n+1)) < j := hi.trans_le (le_of_not_gt hj)
      rw [Function.update_of_ne (ne_of_gt hjpos)]
      congr 1
      apply Finset.prod_congr rfl
      intro l hl
      have hlpos : (0 : Fin (n+1)) < l := hjpos.trans (Finset.mem_filter.mp hl).2
      rw [Function.update_of_ne (ne_of_gt hlpos)]

end CodexAIGC.MixedHodge.SmoothSingular
