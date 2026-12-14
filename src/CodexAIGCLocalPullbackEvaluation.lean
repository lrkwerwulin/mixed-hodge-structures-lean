import CodexAIGCLocalFormRestriction

/-! Genuine point evaluation of quotient pullbacks. The formula is
derived by quotient induction and uses the actual within-domain derivative. -/
noncomputable section
open scoped ContDiff
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem evaluation_pullbackOn {U : Set E} {V : Set F}
    (hU : UniqueDiffOn ℝ U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U)
    (hUV : Set.MapsTo f U V) (n : ℕ) (q : FormOn F V n)
    (x : E) (hx : x ∈ U) :
    evaluation n x hx (pullbackOn hU f hf hUV n q) =
      (evaluation n (f x) (hUV hx) q).compContinuousLinearMap
        (fderivWithin ℝ f U x) := by
  refine Submodule.Quotient.induction_on _ q ?_
  intro α
  rfl

end CodexAIGC.MixedHodge.LocalDifferentialForms
