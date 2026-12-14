import CodexAIGCModelOpenFormCoordinates
import CodexAIGCLocalFormEvaluationLinear

/-! Genuine coordinate-domain quotient forms and native forms on the
model-space open submanifold are canonically linearly equivalent. Only
values on the actual open set enter either inverse. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open LocalDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance modelDomainHasQuotient (U : Set E) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw E U n) (Submodule ℝ (SmoothFormOnRaw E U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw E U n)

def modelDomainFormToNative (U : Opens E) (n : ℕ) :
    FormOn E U n →ₗ[ℝ] SmoothForm (M := U) 𝓘(ℝ,E) n where
  toFun := Quotient.lift (modelRawFormToNative U n) (by
    intro α β h
    apply smoothForm_ext 𝓘(ℝ,E)
    intro x
    exact ((class_eq_iff α β).mp (Quotient.sound h)) x.2)
  map_add' a b := by
    refine Submodule.Quotient.induction_on _ a ?_
    intro α
    refine Submodule.Quotient.induction_on _ b ?_
    intro β
    apply smoothForm_ext 𝓘(ℝ,E)
    intro x
    rfl
  map_smul' r a := by
    refine Submodule.Quotient.induction_on _ a ?_
    intro α
    apply smoothForm_ext 𝓘(ℝ,E)
    intro x
    rfl

theorem modelDomainFormToNative_mk (U : Opens E) (n : ℕ)
    (α : SmoothFormOnRaw E U n) :
    modelDomainFormToNative U n (Submodule.Quotient.mk α) = modelRawFormToNative U n α := rfl

theorem modelDomainFormToNative_value (U : Opens E) (n : ℕ)
    (α : FormOn E U n) (x : U) :
    modelDomainFormToNative U n α x = LocalDifferentialForms.evaluation n (x : E) x.2 α := by
  refine Submodule.Quotient.induction_on _ α ?_
  intro β
  rfl

def modelNativeFormToDomain (U : Opens E) (n : ℕ) :
    SmoothForm (M := U) 𝓘(ℝ,E) n →ₗ[ℝ] FormOn E U n where
  toFun α := Submodule.Quotient.mk (modelNativeFormToRaw U n α)
  map_add' α β := by
    apply (class_eq_iff _ _).mpr
    intro x hx
    change modelNativeFormExtension U n (α+β) (⟨x,hx⟩ : U) =
      modelNativeFormExtension U n α (⟨x,hx⟩ : U) +
        modelNativeFormExtension U n β (⟨x,hx⟩ : U)
    rw [modelNativeFormExtension_apply U n (α+β) ⟨x,hx⟩,
      modelNativeFormExtension_apply U n α ⟨x,hx⟩,
      modelNativeFormExtension_apply U n β ⟨x,hx⟩]
    rfl
  map_smul' r α := by
    apply (class_eq_iff _ _).mpr
    intro x hx
    change modelNativeFormExtension U n (r • α) (⟨x,hx⟩ : U) =
      r • modelNativeFormExtension U n α (⟨x,hx⟩ : U)
    rw [modelNativeFormExtension_apply U n (r • α) ⟨x,hx⟩,
      modelNativeFormExtension_apply U n α ⟨x,hx⟩]
    rfl

def modelOpenFormDomainEquiv (U : Opens E) (n : ℕ) :
    SmoothForm (M := U) 𝓘(ℝ,E) n ≃ₗ[ℝ] FormOn E U n :=
  { modelNativeFormToDomain U n with
    invFun := modelDomainFormToNative U n
    left_inv := by
      intro α
      apply smoothForm_ext 𝓘(ℝ,E)
      intro x
      exact modelNativeFormExtension_apply U n α x
    right_inv := by
      intro α
      refine Submodule.Quotient.induction_on _ α ?_
      intro β
      apply (class_eq_iff _ _).mpr
      intro x hx
      exact modelNativeFormExtension_apply U n (modelRawFormToNative U n β) ⟨x,hx⟩ }

theorem modelOpenFormDomainEquiv_value (U : Opens E) (n : ℕ)
    (α : SmoothForm (M := U) 𝓘(ℝ,E) n) (x : U) :
    LocalDifferentialForms.evaluation n (x : E) x.2 (modelOpenFormDomainEquiv U n α) = α x := by
  exact modelNativeFormExtension_apply U n α x

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
