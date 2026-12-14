import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Prepared genuine operator inverse smoothness, for use in local metric
musical coordinates. No connection smoothness is assumed or asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Manifold
namespace CodexAIGC.MixedHodge.LeviMetricSmoothness
variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}

lemma contDiff_inverse_family (g : X → E ≃L[ℝ] F)
    (hg : ContDiff ℝ n (fun x => (g x : E →L[ℝ] F))) :
    ContDiff ℝ n (fun x => ((g x).symm : F →L[ℝ] E)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
    (contDiffAt_map_inverse (n := n) (g x)).comp x (hg.contDiffAt)

section Manifold
variable {B H M : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ B H)

lemma contMDiff_inverse_family (g : M → E ≃L[ℝ] F)
    (hg : ContMDiff I 𝓘(ℝ, E →L[ℝ] F) n (fun x => (g x : E →L[ℝ] F))) :
    ContMDiff I 𝓘(ℝ, F →L[ℝ] E) n (fun x => ((g x).symm : F →L[ℝ] E)) := by
  intro x
  simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
    (contDiffAt_map_inverse (n := n) (g x)).comp_contMDiffAt
      (f := fun y => (g y : E →L[ℝ] F)) (hg x)
end Manifold
end CodexAIGC.MixedHodge.LeviMetricSmoothness
