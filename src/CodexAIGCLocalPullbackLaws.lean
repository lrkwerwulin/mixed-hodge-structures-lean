import CodexAIGCLocalFormPullback

/-! Identity and composition laws for genuine pullback on domain forms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

local instance lawsDomainHasQuotient
    (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] (U : Set D) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw D U n) (Submodule ℝ (SmoothFormOnRaw D U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw D U n)

theorem pullbackOn_id {U : Set E} (hU : UniqueDiffOn ℝ U) (n : ℕ) :
    pullbackOn hU id contDiffOn_id (fun _ hx => hx) n =
      LinearMap.id (R := ℝ) (M := FormOn E U n) := by
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro α
  change (Submodule.Quotient.mk
    (rawPullbackWithin hU id contDiffOn_id (fun _ hx => hx) n α) : FormOn E U n) =
      Submodule.Quotient.mk α
  apply (class_eq_iff _ _).mpr
  intro x hx
  rw [rawPullbackWithin_apply, fderivWithin_id (hU x hx)]
  ext v
  rfl

theorem pullbackOn_comp {U : Set E} {V : Set F} {W : Set G}
    (hU : UniqueDiffOn ℝ U) (hV : UniqueDiffOn ℝ V)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f U) (hUV : Set.MapsTo f U V)
    (g : F → G) (hg : ContDiffOn ℝ ∞ g V) (hVW : Set.MapsTo g V W) (n : ℕ) :
    pullbackOn hU (g ∘ f) (hg.comp hf hUV) (hVW.comp hUV) n =
      (pullbackOn hU f hf hUV n).comp (pullbackOn hV g hg hVW n) := by
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro α
  change (Submodule.Quotient.mk
    (rawPullbackWithin hU (g ∘ f) (hg.comp hf hUV) (hVW.comp hUV) n α) :
      FormOn E U n) = Submodule.Quotient.mk
        (rawPullbackWithin hU f hf hUV n (rawPullbackWithin hV g hg hVW n α))
  apply (class_eq_iff _ _).mpr
  intro x hx
  simp only [rawPullbackWithin_apply]
  rw [fderivWithin_comp x
    (hg.differentiableOn (by simp) (f x) (hUV hx))
    (hf.differentiableOn (by simp) x hx) hUV (hU x hx)]
  ext v
  rfl

end CodexAIGC.MixedHodge.LocalDifferentialForms
