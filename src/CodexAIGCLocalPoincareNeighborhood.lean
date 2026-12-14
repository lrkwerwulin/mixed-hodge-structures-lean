import CodexAIGCLocalTranslatedPoincare
import CodexAIGCLocalClosedZeroRestriction

/-! Every positive-degree closed domain-form section
has an actual primitive after restriction to a small open ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Topology
open CategoryTheory TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
open Set Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem closedForm_locally_exact (U : Opens E) (x : E) (hx : x ∈ U)
    (n : ℕ) (α : FormOn E U (n + 1))
    (hclosed : exteriorDerivativeOn U.isOpen.uniqueDiffOn (n + 1) α = 0) :
    ∃ (V : Opens E) (_hxV : x ∈ V) (iVU : V ⟶ U) (β : FormOn E V n),
      exteriorDerivativeOn V.isOpen.uniqueDiffOn n β = formRestriction iVU.le (n + 1) α := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  let V : Opens E := ⟨ball x r, isOpen_ball⟩
  let iVU : V ⟶ U := homOfLE hball
  have hδ : exteriorDerivativeOn V.isOpen.uniqueDiffOn (n + 1)
      (formRestriction iVU.le (n + 1) α) = 0 := by
    rw [closedZeroExteriorDerivativeOn_formRestriction V.isOpen U.isOpen iVU.le,
      hclosed, map_zero]
  obtain ⟨β, hβ⟩ := formOn_ball_poincare x hr n
    (formRestriction iVU.le (n + 1) α) hδ
  exact ⟨V, mem_ball_self hr, iVU, β, hβ⟩

end CodexAIGC.MixedHodge.LocalDifferentialForms

