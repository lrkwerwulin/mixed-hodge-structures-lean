import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Star
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic

/-! Prepared/unverified. Genuine uniform radial neighborhoods in an open
star-shaped domain, derived from the compact tube lemma. -/
namespace CodexAIGC.MixedHodge.RadialForms
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma radial_closedBall_tube {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    {x : E} (hx : x ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall x ε, t • y ∈ U := by
  have hcont : Continuous (fun p : ℝ × E => p.1 • p.2) :=
    continuous_fst.smul continuous_snd
  have hsub : Icc (0 : ℝ) 1 ×ˢ ({x} : Set E) ⊆
      (fun p : ℝ × E => p.1 • p.2) ⁻¹' U := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    have hy' : y = x := mem_singleton_iff.mp hy
    subst y
    exact hstar.smul_mem hx ht.1 ht.2
  obtain ⟨T, V, hT, hV, hTI, hVx, hTV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (hU.preimage hcont) hsub
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV x (hVx (mem_singleton x))
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro t ht y hy
  have hyv : y ∈ V := hball (lt_of_le_of_lt hy (half_lt_self hr))
  exact hTV (show (t, y) ∈ T ×ˢ V from ⟨hTI ht, hyv⟩)

end CodexAIGC.MixedHodge.RadialForms


