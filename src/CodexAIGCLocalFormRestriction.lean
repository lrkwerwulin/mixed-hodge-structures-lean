import CodexAIGCLocalFormPullback

/-! Genuine restriction of domain forms, including the value dictionary
and equality with identity-map pullback on uniquely differentiable domains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance restrictionDomainHasQuotient (U : Set E) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw E U n) (Submodule ℝ (SmoothFormOnRaw E U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw E U n)

def rawRestriction {U V : Set E} (hUV : U ⊆ V) (n : ℕ) :
    SmoothFormOnRaw E V n →ₗ[ℝ] SmoothFormOnRaw E U n where
  toFun α := ⟨α.val, (rawForm_contDiffOn α).mono hUV⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def formRestriction {U V : Set E} (hUV : U ⊆ V) (n : ℕ) :
    FormOn E V n →ₗ[ℝ] FormOn E U n where
  toFun := Quotient.lift
    (fun α : SmoothFormOnRaw E V n =>
      (Submodule.Quotient.mk (rawRestriction hUV n α) : FormOn E U n)) (by
        intro α β hab
        apply (class_eq_iff _ _).mpr
        intro x hx
        exact ((class_eq_iff α β).mp (Quotient.sound hab)) (hUV hx))
  map_add' a b := by
    refine Submodule.Quotient.induction_on _ a ?_
    intro α
    refine Submodule.Quotient.induction_on _ b ?_
    intro β
    change Submodule.Quotient.mk (rawRestriction hUV n (α + β)) =
      (Submodule.Quotient.mk (rawRestriction hUV n α + rawRestriction hUV n β) : FormOn E U n)
    rw [map_add]
  map_smul' c a := by
    refine Submodule.Quotient.induction_on _ a ?_
    intro α
    change Submodule.Quotient.mk (rawRestriction hUV n (c • α)) =
      (Submodule.Quotient.mk (c • rawRestriction hUV n α) : FormOn E U n)
    rw [map_smul]

@[simp] theorem formRestriction_mk {U V : Set E} (hUV : U ⊆ V) (n : ℕ)
    (α : SmoothFormOnRaw E V n) :
    formRestriction hUV n (Submodule.Quotient.mk α) =
      Submodule.Quotient.mk (rawRestriction hUV n α) := rfl

theorem formRestriction_eq_pullbackOn {U V : Set E}
    (hU : UniqueDiffOn ℝ U) (hUV : U ⊆ V) (n : ℕ) :
    formRestriction hUV n = pullbackOn hU id contDiffOn_id (fun _ hx => hUV hx) n := by
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro α
  apply (class_eq_iff _ _).mpr
  intro x hx
  rw [rawPullbackWithin_apply, fderivWithin_id (hU x hx)]
  ext v
  rfl

@[simp] theorem evaluation_formRestriction {U V : Set E} (hUV : U ⊆ V) (n : ℕ)
    (q : FormOn E V n) (x : E) (hx : x ∈ U) :
    evaluation n x hx (formRestriction hUV n q) = evaluation n x (hUV hx) q := by
  refine Submodule.Quotient.induction_on _ q ?_
  intro α
  rfl

theorem formOn_ext {U : Set E} {n : ℕ} (q r : FormOn E U n)
    (h : ∀ x (hx : x ∈ U), evaluation n x hx q = evaluation n x hx r) : q = r := by
  revert h
  refine Submodule.Quotient.induction_on _ q ?_
  intro α
  refine Submodule.Quotient.induction_on _ r ?_
  intro β h
  exact (class_eq_iff α β).mpr (fun x hx => h x hx)

end CodexAIGC.MixedHodge.LocalDifferentialForms
