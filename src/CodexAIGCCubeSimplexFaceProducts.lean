import CodexAIGCCubeSimplexPolynomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Basic

/-! Actual products along an inserted lower cubical face. These identities
retain ordered tails, which are needed for simplex face orientation. -/
noncomputable section
open scoped BigOperators
namespace CodexAIGC.MixedHodge.SmoothSingular

theorem cubeLowerFace_fullProduct (n : ℕ) (i : Fin (n+1))
    (x : Fin n → ℝ) :
    (∏ j : Fin (n+1), (1 - i.insertNth (α := fun _ => ℝ) 0 x j)) =
      ∏ j : Fin n, (1-x j) := by
  rw [Fin.prod_univ_succAbove _ i]
  simp

theorem cubeLowerFace_tailProduct (n : ℕ) (i : Fin (n+1))
    (x : Fin n → ℝ) (k : Fin n) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin (n+1) => i.succAbove k < j),
      (1 - i.insertNth (α := fun _ => ℝ) 0 x j)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => k < j), (1-x j) := by
  simp only [Finset.prod_filter]
  rw [Fin.prod_univ_succAbove _ i]
  have hp : (if i.succAbove k < i then
      1 - i.insertNth (α := fun _ => ℝ) 0 x i else 1) = (1:ℝ) := by
    simp
  rw [hp, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Fin.succAbove_lt_succAbove_iff, Fin.insertNth_apply_succAbove]

theorem cubeSimplexPolynomial_lowerFace_zeroCoordinate (n : ℕ)
    (i : Fin (n+1)) (x : Fin n → ℝ) :
    cubeSimplexPolynomial (n+1) (i.insertNth 0 x) 0 =
      cubeSimplexPolynomial n x 0 := by
  simpa only [cubeSimplexPolynomial, Fin.cases_zero] using
    cubeLowerFace_fullProduct n i x

theorem cubeSimplexPolynomial_lowerFace_deletedCoordinate (n : ℕ)
    (i : Fin (n+1)) (x : Fin n → ℝ) :
    cubeSimplexPolynomial (n+1) (i.insertNth 0 x) i.succ = 0 := by
  simp [cubeSimplexPolynomial]

theorem cubeSimplexPolynomial_lowerFace_keptCoordinate (n : ℕ)
    (i : Fin (n+1)) (x : Fin n → ℝ) (k : Fin n) :
    cubeSimplexPolynomial (n+1) (i.insertNth 0 x) (i.succAbove k).succ =
      cubeSimplexPolynomial n x k.succ := by
  simp only [cubeSimplexPolynomial, Fin.cases_succ, Fin.insertNth_apply_succAbove]
  rw [cubeLowerFace_tailProduct]

end CodexAIGC.MixedHodge.SmoothSingular
