import Mathlib.Analysis.BoxIntegral.Box.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The unit cube includes dimension zero, where its genuine product
Lebesgue measure is the Dirac probability measure on the empty tuple. -/
noncomputable section
open Set MeasureTheory BoxIntegral
namespace CodexAIGC.MixedHodge.SmoothSingular

def unitCubeBox (n : ℕ) : Box (Fin n) where
  lower := 0
  upper := 1
  lower_lt_upper _ := zero_lt_one

lemma unitCubeBox_zero_set : (unitCubeBox 0 : Set (Fin 0 → ℝ)) = univ := by
  ext x
  simp only [Box.mem_coe,unitCubeBox,Box.mem_mk,Set.mem_univ,iff_true]
  intro i
  exact Fin.elim0 i

lemma unitCubeBox_zero_integral (f : (Fin 0 → ℝ) → ℝ) :
    (∫ x in (unitCubeBox 0 : Set (Fin 0 → ℝ)), f x) = f 0 := by
  rw [unitCubeBox_zero_set,setIntegral_univ,Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
  exact integral_dirac f 0

end CodexAIGC.MixedHodge.SmoothSingular
