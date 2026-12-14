import CodexAIGCUnitCubeBochnerNormalization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Genuine product-Lebesgue integration on the one-dimensional cube
agrees with the oriented interval integral, via the actual pi equivalence. -/
noncomputable section
open Set MeasureTheory
namespace CodexAIGC.MixedHodge.SmoothSingular

lemma unitCubeBox_one_integral (f : (Fin 1 → ℝ) → ℝ) :
    (∫ x in (unitCubeBox 1 : Set (Fin 1 → ℝ)), f x) =
      ∫ t in (0 : ℝ)..1, f (fun _ => t) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have he : MeasurePreserving e volume volume := volume_preserving_piUnique _
  have hp : e.symm ⁻¹' (unitCubeBox 1 : Set (Fin 1 → ℝ)) = Ioc (0 : ℝ) 1 := by
    ext t
    change (∀ i : Fin 1, t ∈ Ioc (0 : ℝ) 1) ↔ t ∈ Ioc (0 : ℝ) 1
    exact ⟨fun h => h 0,fun h _ => h⟩
  have h := (he.symm e).setIntegral_preimage_emb e.symm.measurableEmbedding f
    (unitCubeBox 1 : Set (Fin 1 → ℝ))
  rw [hp] at h
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact h.symm

end CodexAIGC.MixedHodge.SmoothSingular
