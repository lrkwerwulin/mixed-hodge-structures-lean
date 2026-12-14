import CodexAIGCAngularCubeIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace CodexAIGC.AngularCubeIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev frame (n : ℕ) (i : Fin n) : Fin n → ℝ := Pi.single i 1

private theorem hasDerivAt_insertNth {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ)
    (t : ℝ) : HasDerivAt (fun s => i.insertNth s y) (frame (n + 1) i) t := by
  apply hasDerivAt_pi.mpr
  refine (Fin.forall_iff_succAbove (P := fun j =>
    HasDerivAt (fun s : ℝ => i.insertNth (α := fun _ => ℝ) s y j) (frame (n + 1) i j) t) i).mpr ?_
  constructor
  · rw [show (fun s : ℝ => i.insertNth (α := fun _ => ℝ) s y i) = id from
        funext (fun s => by simp only [Fin.insertNth_apply_same, id_eq])]
    simpa only [frame, Pi.single_eq_same] using hasDerivAt_id t
  · intro j
    simpa [frame, Pi.single_eq_of_ne (Fin.succAbove_ne _ _)] using
      (hasDerivAt_const t (y j))

/-- A globally defined periodic primitive has zero top-degree period. This
uses the exterior derivative on actual continuous alternating forms. -/
theorem period_extDeriv {n : ℕ}
    {ω : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] E}
    (hω : ContDiff ℝ 1 ω)
    (hPer : ∀ (i : Fin (n + 1)) (y : Fin n → ℝ),
      Function.Periodic (fun t => ω (i.insertNth t y)) 1) :
    period (fun x => extDeriv ω x (frame (n + 1))) = 0 := by
  let φ (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : E :=
    (-1 : ℝ) ^ i.val • ω x (i.removeNth (frame (n + 1)))
  let g (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : E :=
    fderiv ℝ (φ i) x (frame (n + 1) i)
  have hφ (i : Fin (n + 1)) : ContDiff ℝ 1 (φ i) := by
    have h := (ContinuousAlternatingMap.apply ℝ (Fin (n + 1) → ℝ) E
      (i.removeNth (frame (n + 1)))).contDiff.comp hω
    exact h.const_smul _
  have hg (i : Fin (n + 1)) : Continuous (g i) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((hφ i).continuous_fderiv one_ne_zero).continuousAt.clm_apply continuousAt_const
  have hPerφ (i : Fin (n + 1)) (y : Fin n → ℝ) :
      Function.Periodic (fun t => φ i (i.insertNth t y)) 1 :=
    fun t => congrArg (fun a => (-1 : ℝ) ^ i.val • a (i.removeNth (frame (n + 1)))) (hPer i y t)
  have hD (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
      HasDerivAt (fun s => φ i (i.insertNth s y)) (g i (i.insertNth t y)) t := by
    let z : Fin (n + 1) → ℝ := i.insertNth t y
    have h : HasFDerivAt (φ i) (fderiv ℝ (φ i) z) z :=
      ((hφ i).differentiable one_ne_zero z).hasFDerivAt
    simpa only [Function.comp_def, g, z] using h.comp_hasDerivAt t (hasDerivAt_insertNth i y t)
  have hSum (x : Fin (n + 1) → ℝ) :
      extDeriv ω x (frame (n + 1)) = ∑ i, g i x := by
    rw [extDeriv_apply (hω.differentiable one_ne_zero x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one]
    let ψ (z : Fin (n + 1) → ℝ) := ω z (i.removeNth (frame (n + 1)))
    change (-1 : ℝ) ^ i.val • fderiv ℝ ψ x (frame (n + 1) i) =
      fderiv ℝ (((-1 : ℝ) ^ i.val) • ψ) x (frame (n + 1) i)
    rw [fderiv_const_smul_field]
    rfl
  calc
    period (fun x => extDeriv ω x (frame (n + 1))) =
        period (fun x => ∑ i, g i x) := congrArg period (funext hSum)
    _ = ∑ i, period (g i) := integral_finsetSum _ (fun i _ => integrableOn_cube (hg i))
    _ = 0 := by simp only [period_coordinateDerivative _ (hg _) (hPerφ _) (hD _),
      Finset.sum_const_zero]

theorem constant_coefficient_eq_zero_of_exact {n : ℕ}
    {ω : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] E}
    (hω : ContDiff ℝ 1 ω)
    (hPer : ∀ (i : Fin (n + 1)) (y : Fin n → ℝ),
      Function.Periodic (fun t => ω (i.insertNth t y)) 1)
    {value : E} (hvalue : ∀ x, extDeriv ω x (frame (n + 1)) = value) : value = 0 := by
  have h := period_extDeriv hω hPer
  rw [funext hvalue, period_const] at h
  exact h

#print axioms period_extDeriv
#print axioms constant_coefficient_eq_zero_of_exact

end CodexAIGC.AngularCubeIntegral