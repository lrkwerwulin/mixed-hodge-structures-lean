import CodexAIGCUpstreamAlternatizationCompat
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuous two-forms obtained from bounded bilinear forms, with
the actual factor 1/2 in alternatization. These constructions retain the
original topology and are natural under arbitrary continuous linear maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open ContinuousLinearMap
open scoped ContDiff

namespace CodexAIGC.Voisin.Ch03

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def bilinearMultilinear (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
  (((ContinuousMultilinearMap.ofSubsingletonₗᵢ ℝ E (G' := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap).comp B).uncurryLeft

@[simp] theorem bilinearMultilinear_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (v : Fin 2 → E) :
    bilinearMultilinear B v = B (v 0) (v 1) := rfl

def bilinearTwoForm (B : E →L[ℝ] E →L[ℝ] ℝ) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  (1/2 : ℝ) • (bilinearMultilinear B).alternatization

theorem bilinearTwoForm_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (v : Fin 2 → E) :
    bilinearTwoForm B v = (B (v 0) (v 1) - B (v 1) (v 0)) / 2 := by
  have he : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  simp only [bilinearTwoForm, ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply]
  rw [he]
  rw [Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp [bilinearMultilinear_apply, Function.comp_def, Equiv.Perm.sign_swap]
  ring

theorem bilinearTwoForm_of_skew (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v, B u v = -B v u) (v : Fin 2 → E) :
    bilinearTwoForm B v = B (v 0) (v 1) := by
  rw [bilinearTwoForm_apply, hB (v 1) (v 0)]
  ring

theorem bilinearMultilinear_isBoundedLinearMap :
    IsBoundedLinearMap ℝ (bilinearMultilinear (E := E)) := by
  refine ⟨⟨?_, ?_⟩, 1, zero_lt_one, ?_⟩
  · intro A B
    ext v
    rfl
  · intro c B
    ext v
    rfl
  · intro B
    rw [one_mul]
    apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg B)
    intro v
    simp only [bilinearMultilinear_apply, Fin.prod_univ_two]
    calc
      ‖B (v 0) (v 1)‖ ≤ ‖B (v 0)‖ * ‖v 1‖ := (B (v 0)).le_opNorm _
      _ ≤ (‖B‖ * ‖v 0‖) * ‖v 1‖ :=
        mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
      _ = ‖B‖ * (‖v 0‖ * ‖v 1‖) := mul_assoc _ _ _

def bilinearMultilinearL : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ]
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
  bilinearMultilinear_isBoundedLinearMap.toContinuousLinearMap

def bilinearTwoFormL : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ :=
  (1/2 : ℝ) • ((ContinuousMultilinearMap.alternatizationL).comp bilinearMultilinearL)

@[simp] theorem bilinearTwoFormL_apply (B : E →L[ℝ] E →L[ℝ] ℝ) :
    bilinearTwoFormL B = bilinearTwoForm B := rfl

theorem bilinearTwoForm_contDiff {r : ℕ∞ω} : ContDiff ℝ r (bilinearTwoForm (E := E)) := by
  have hm : ContDiff ℝ r (bilinearMultilinear (E := E)) :=
    bilinearMultilinear_isBoundedLinearMap.contDiff
  have ha : ContDiff ℝ r (fun B : E →L[ℝ] E →L[ℝ] ℝ =>
      (bilinearMultilinear B).alternatization) :=
    (ContinuousMultilinearMap.alternatizationL (𝕜 := ℝ) (E := E) (F := ℝ) (ι := Fin 2)).contDiff.comp hm
  exact (contDiff_const : ContDiff ℝ r
    (fun _ : E →L[ℝ] E →L[ℝ] ℝ => (1/2 : ℝ))).smul ha

theorem bilinearTwoForm_natural (B : F →L[ℝ] F →L[ℝ] ℝ) (L : E →L[ℝ] F) :
    bilinearTwoForm ((ContinuousLinearMap.compL ℝ E F ℝ).flip L |>.comp (B.comp L)) =
      (bilinearTwoForm B).compContinuousLinearMap L := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, bilinearTwoForm_apply]
  rfl

def twoFormBilinear (a : E [⋀^Fin 2]→L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    a.toContinuousMultilinearMap.curryLeft

@[simp] theorem twoFormBilinear_apply (a : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    twoFormBilinear a u v = a ![u,v] := by
  change a (Matrix.vecCons u (Fin.snoc 0 v)) = a ![u,v]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem twoFormBilinear_skew (a : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    twoFormBilinear a u v = -twoFormBilinear a v u := by
  have hd (v : E) : twoFormBilinear a v v = 0 := by
    rw [twoFormBilinear_apply]
    exact a.map_eq_zero_of_eq ![v,v] (i := 0) (j := 1) rfl (by decide)
  have h := hd (u+v)
  simp only [map_add, ContinuousLinearMap.add_apply, hd, zero_add, add_zero] at h
  linarith

@[simp] theorem bilinearTwoForm_twoFormBilinear (a : E [⋀^Fin 2]→L[ℝ] ℝ) :
    bilinearTwoForm (twoFormBilinear a) = a := by
  ext v
  rw [bilinearTwoForm_of_skew _ (twoFormBilinear_skew a)]
  rw [twoFormBilinear_apply]
  change a ![v 0,v 1] = a v
  congr 1
  ext i
  fin_cases i <;> rfl

end CodexAIGC.Voisin.Ch03
