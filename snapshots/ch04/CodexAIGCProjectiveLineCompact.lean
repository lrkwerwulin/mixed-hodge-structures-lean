import CodexAIGCProjectiveLineSeparated
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

noncomputable section
set_option autoImplicit false

open Metric Set Topology
open scoped CodexAIGC.ProjectiveLineCoordinates

namespace CodexAIGC.ProjectiveLineCoordinates

variable {n : ℕ}

private abbrev unitSphere (n : ℕ) := sphere (0 : Fin (n+1) → ℂ) 1

private def sphereVector (v : unitSphere n) : NonzeroVector ℂ n :=
  ⟨v.val, by
    intro h
    have hv := mem_sphere_zero_iff_norm.1 v.property
    simp [h] at hv⟩

private def sphereLine (v : unitSphere n) : Line ℂ n := spanLine (sphereVector v)

private theorem continuous_sphereLine : Continuous (sphereLine (n := n)) :=
  isQuotientMap_spanLine.continuous.comp (continuous_subtype_val.subtype_mk _)

private theorem sphereLine_surjective : Function.Surjective (sphereLine (n := n)) := by
  intro L
  obtain ⟨v, rfl⟩ := spanLine_surjective L
  let c : ℂ := (‖v.val‖⁻¹ : ℝ)
  let w : Fin (n+1) → ℂ := c • v.val
  have hw : ‖w‖ = 1 := by
    dsimp only [w, c]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.property)]
  let w' : unitSphere n := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  refine ⟨w', (spanLine_eq_iff_minors (sphereVector w') v).2 ?_⟩
  intro i j
  change c * v.val i * v.val j = c * v.val j * v.val i
  ac_rfl

/-- The projective space in its quotient topology is the continuous image
of the compact unit sphere under the map sending a vector to its line. -/
theorem compactSpace_line : CompactSpace (Line ℂ n) := by
  letI : CompactSpace (unitSphere n) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  constructor
  rw [← Set.range_eq_univ.mpr sphereLine_surjective, ← Set.image_univ]
  exact isCompact_univ.image continuous_sphereLine

end CodexAIGC.ProjectiveLineCoordinates
