import CodexAIGCLocalSmoothPullbackWithin
import CodexAIGCLocalExteriorDerivativeOn

/-! Actual pullback on domain-form quotients and its chain-map identity.
The representative-independence follows from values on the target domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance pullbackDomainHasQuotient
    (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] (U : Set D) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw D U n) (Submodule ℝ (SmoothFormOnRaw D U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw D U n)

def pullbackOn {U : Set E} {V : Set F}
    (hU : UniqueDiffOn ℝ U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U)
    (hUV : Set.MapsTo f U V) (n : ℕ) : FormOn F V n →ₗ[ℝ] FormOn E U n where
  toFun := Quotient.lift
    (fun α : SmoothFormOnRaw F V n =>
      (Submodule.Quotient.mk (rawPullbackWithin hU f hf hUV n α) : FormOn E U n)) (by
        intro α β hab
        apply (class_eq_iff _ _).mpr
        exact rawPullbackWithin_eqOn hU f hf hUV α β
          ((class_eq_iff α β).mp (Quotient.sound hab)))
  map_add' a b := by
    refine Submodule.Quotient.induction_on _ a ?_
    intro α
    refine Submodule.Quotient.induction_on _ b ?_
    intro β
    change Submodule.Quotient.mk (rawPullbackWithin hU f hf hUV n (α + β)) =
      (Submodule.Quotient.mk (rawPullbackWithin hU f hf hUV n α +
        rawPullbackWithin hU f hf hUV n β) : FormOn E U n)
    rw [map_add]
  map_smul' c a := by
    refine Submodule.Quotient.induction_on _ a ?_
    intro α
    change Submodule.Quotient.mk (rawPullbackWithin hU f hf hUV n (c • α)) =
      (Submodule.Quotient.mk (c • rawPullbackWithin hU f hf hUV n α) : FormOn E U n)
    rw [map_smul]

@[simp] theorem pullbackOn_mk {U : Set E} {V : Set F}
    (hU : UniqueDiffOn ℝ U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U)
    (hUV : Set.MapsTo f U V) (n : ℕ) (α : SmoothFormOnRaw F V n) :
    pullbackOn hU f hf hUV n (Submodule.Quotient.mk α) =
      Submodule.Quotient.mk (rawPullbackWithin hU f hf hUV n α) := rfl

theorem exteriorDerivativeOn_comp_pullbackOn {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : UniqueDiffOn ℝ V)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f U) (hUV : Set.MapsTo f U V) (n : ℕ) :
    (exteriorDerivativeOn hU.uniqueDiffOn n).comp
      (pullbackOn hU.uniqueDiffOn f hf hUV n) =
      (pullbackOn hU.uniqueDiffOn f hf hUV (n+1)).comp (exteriorDerivativeOn hV n) := by
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro α
  change (Submodule.Quotient.mk (rawExteriorDerivative hU.uniqueDiffOn n
    (rawPullbackWithin hU.uniqueDiffOn f hf hUV n α)) : FormOn E U (n+1)) =
      Submodule.Quotient.mk (rawPullbackWithin hU.uniqueDiffOn f hf hUV (n+1)
        (rawExteriorDerivative hV n α))
  exact (class_eq_iff _ _).mpr (rawExteriorDerivative_pullbackWithin hU hV f hf hUV n α)

end CodexAIGC.MixedHodge.LocalDifferentialForms
