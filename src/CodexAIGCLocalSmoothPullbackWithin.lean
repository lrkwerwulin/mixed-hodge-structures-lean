import CodexAIGCLocalSmoothDifferentialForms
import CodexAIGCAlternatingPullbackSmoothness

/-! Pullback of genuine smooth forms on coordinate domains. The derivative
is taken within the source domain, and all differential identities are
asserted on that domain. No values outside it enter the assertion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_pullbackWithin {U : Set E} {V : Set F}
    (hU : UniqueDiffOn ℝ U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U)
    (hUV : Set.MapsTo f U V) {n : ℕ} (α : SmoothFormOnRaw F V n) :
    ContDiffOn ℝ ∞ (fun x =>
      (α (f x)).compContinuousLinearMap (fderivWithin ℝ f U x)) U := by
  have hdf : ContDiffOn ℝ ∞ (fderivWithin ℝ f U) U :=
    hf.fderivWithin hU (m := ∞) (by simp)
  have hop := (ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := E) (F := F) (G := ℝ) (ι := Fin n) ∞).comp_contDiffOn hdf
  exact hop.clm_apply ((rawForm_contDiffOn α).comp hf hUV)

def rawPullbackWithin {U : Set E} {V : Set F}
    (hU : UniqueDiffOn ℝ U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U)
    (hUV : Set.MapsTo f U V) (n : ℕ) :
    SmoothFormOnRaw F V n →ₗ[ℝ] SmoothFormOnRaw E U n where
  toFun α := ⟨fun x =>
    (α (f x)).compContinuousLinearMap (fderivWithin ℝ f U x),
    smooth_pullbackWithin hU f hf hUV α⟩
  map_add' α β := by
    apply Subtype.ext
    funext x
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (fderivWithin ℝ f U x)).map_add _ _
  map_smul' c α := by
    apply Subtype.ext
    funext x
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (fderivWithin ℝ f U x)).map_smul c _

@[simp] theorem rawPullbackWithin_apply {U : Set E} {V : Set F}
    (hU : UniqueDiffOn ℝ U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U)
    (hUV : Set.MapsTo f U V) (n : ℕ) (α : SmoothFormOnRaw F V n) (x : E) :
    rawPullbackWithin hU f hf hUV n α x =
      (α (f x)).compContinuousLinearMap (fderivWithin ℝ f U x) := rfl

theorem rawPullbackWithin_eqOn {U : Set E} {V : Set F}
    (hU : UniqueDiffOn ℝ U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U)
    (hUV : Set.MapsTo f U V) {n : ℕ} (α β : SmoothFormOnRaw F V n)
    (h : Set.EqOn (α : F → F [⋀^Fin n]→L[ℝ] ℝ) β V) :
    Set.EqOn (rawPullbackWithin hU f hf hUV n α : E → E [⋀^Fin n]→L[ℝ] ℝ)
      (rawPullbackWithin hU f hf hUV n β) U := by
  intro x hx
  simp only [rawPullbackWithin_apply, h (hUV hx)]

theorem rawExteriorDerivative_pullbackWithin {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : UniqueDiffOn ℝ V)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f U) (hUV : Set.MapsTo f U V)
    (n : ℕ) (α : SmoothFormOnRaw F V n) :
    Set.EqOn
      (rawExteriorDerivative hU.uniqueDiffOn n
        (rawPullbackWithin hU.uniqueDiffOn f hf hUV n α) :
          E → E [⋀^Fin (n+1)]→L[ℝ] ℝ)
      (rawPullbackWithin hU.uniqueDiffOn f hf hUV (n+1)
        (rawExteriorDerivative hV n α)) U := by
  intro x hx
  have hxc : x ∈ closure (interior U) := by
    rw [hU.interior_eq]
    exact subset_closure hx
  exact extDerivWithin_pullback
    ((rawForm_contDiffOn α).differentiableOn (by simp) (f x) (hUV hx))
    (hf x hx) real_minSmoothness_two_le_infty hU.uniqueDiffOn hxc hx hUV

end CodexAIGC.MixedHodge.LocalDifferentialForms
