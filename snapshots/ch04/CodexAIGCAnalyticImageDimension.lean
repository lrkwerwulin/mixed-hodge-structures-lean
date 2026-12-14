import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology NNReal ENNReal

namespace CodexAIGC.ComplexAnalysis

private theorem real_finrank_complex_coordinates (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (ι → ℂ) = Fintype.card ι * 2 := by
  simp [Module.finrank_pi_fintype]

/-- A locally open analytic map on complex coordinate spaces has at least
as many input coordinates as output coordinates. The derivative gives a
Lipschitz germ, and its image contains a full target neighborhood. -/
theorem card_target_le_of_analytic_map_nhds {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → ℂ) → κ → ℂ} {p : ι → ℂ}
    (h : AnalyticAt ℂ f p) (hMap : Filter.map f (𝓝 p) = 𝓝 (f p)) :
    Fintype.card κ ≤ Fintype.card ι := by
  obtain ⟨K, U, hU, hLip⟩ := h.hasStrictFDerivAt.exists_lipschitzOnWith
  have hIm : f '' U ∈ 𝓝 (f p) := by
    rw [← hMap]
    exact image_mem_map hU
  have hdim : (Module.finrank ℝ (κ → ℂ) : ℝ≥0∞) ≤ Module.finrank ℝ (ι → ℂ) := by
    calc
      (Module.finrank ℝ (κ → ℂ) : ℝ≥0∞) = dimH (f '' U) :=
        (Real.dimH_of_mem_nhds hIm).symm
      _ ≤ dimH U := hLip.dimH_image_le
      _ = Module.finrank ℝ (ι → ℂ) := Real.dimH_of_mem_nhds hU
  have hdim' : Module.finrank ℝ (κ → ℂ) ≤ Module.finrank ℝ (ι → ℂ) := by
    exact_mod_cast hdim
  rw [real_finrank_complex_coordinates κ, real_finrank_complex_coordinates ι] at hdim'
  omega

#print axioms card_target_le_of_analytic_map_nhds

end CodexAIGC.ComplexAnalysis
