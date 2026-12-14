import CodexAIGCRadialDomainTube
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded

/-! Prepared/unverified. Actual derivative bounds on a compact time interval
and finite-dimensional closed ball, from genuine C¹ regularity. No bound on
the derivative or integral smoothness is assumed as an input. -/
open scoped ContDiff
namespace CodexAIGC.MixedHodge.RadialForms
open Set Metric
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
lemma compact_parameter_bound (f : ℝ × E → F) (x : E) (r : ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ closedBall x r)) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall x r, ‖f (t, y)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x r)).exists_bound_of_continuousOn hf
  exact ⟨C, fun t ht y hy => hC (t, y) ⟨ht, hy⟩⟩

lemma compact_parameter_fderiv_bound {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ 1 f Ω) (x : E) (r : ℝ)
    (hsub : Icc (0 : ℝ) 1 ×ˢ closedBall x r ⊆ Ω) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall x r,
      ‖fderiv ℝ f (t, y)‖ ≤ C := by
  exact compact_parameter_bound (fderiv ℝ f) x r
    ((hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hsub)

/-- Every actual derivative order has a compact uniform bound, derived from
joint C∞ regularity on an open neighborhood of the parameter product. -/
lemma compact_parameter_iteratedFDeriv_bound {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f Ω) (x : E) (r : ℝ) (m : ℕ)
    (hsub : Icc (0 : ℝ) 1 ×ˢ closedBall x r ⊆ Ω) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall x r,
      ‖iteratedFDeriv ℝ m f (t, y)‖ ≤ C := by
  have hw := hf.continuousOn_iteratedFDerivWithin (m := m) (WithTop.coe_le_coe.mpr le_top) hΩ.uniqueDiffOn
  have hg : ContinuousOn (iteratedFDeriv ℝ m f) Ω := by
    apply hw.congr
    intro p hp
    exact (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) m hΩ hp).symm
  exact compact_parameter_bound (iteratedFDeriv ℝ m f) x r (hg.mono hsub)

end CodexAIGC.MixedHodge.RadialForms



