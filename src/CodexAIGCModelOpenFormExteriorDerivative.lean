import CodexAIGCModelOpenFormDomainEquiv
import CodexAIGCManifoldCoefficientChartDictionary

/-! The native exterior derivative on an actual model-space open
submanifold agrees with the genuine domain-quotient exterior derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open LocalDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance derivativeDomainHasQuotient (U : Set E) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw E U n) (Submodule ℝ (SmoothFormOnRaw E U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw E U n)

theorem modelOpen_extChartAt_target (U : Opens E) (x₀ : U) :
    (extChartAt 𝓘(ℝ,E) x₀).target = (U : Set E) := by
  simp [Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_def,mfld_simps]

theorem modelOpen_extChartAt_apply (U : Opens E) (x₀ x : U) :
    extChartAt 𝓘(ℝ,E) x₀ x = (x : E) := by
  simp [extChartAt,Opens.chartAt_eq]

theorem modelOpen_chartCoefficients_value (U : Opens E) (n : ℕ)
    (α : SmoothForm (M := U) 𝓘(ℝ,E) n) (x₀ : U) (z : E) (hz : z ∈ U) :
    chartCoefficients 𝓘(ℝ,E) α x₀ z = α ⟨z,hz⟩ := by
  have hz' : z ∈ (extChartAt 𝓘(ℝ,E) x₀).target := by
    rw [modelOpen_extChartAt_target]
    change z ∈ U
    exact hz
  let x := (extChartAt 𝓘(ℝ,E) x₀).symm z
  have hx := (extChartAt 𝓘(ℝ,E) x₀).map_target hz'
  change ContinuousAlternatingMap.inCoordinates
    (E₁ := (TangentSpace 𝓘(ℝ,E) : U → Type u)) (E₂ := Bundle.Trivial U ℝ)
    E ℝ x₀ x x₀ x (α x) = _
  rw [openAmbient_inCoordinates 𝓘(ℝ,E) n x₀ x hx,modelAlternatingCoordinates]
  have heq : x = ⟨z,hz⟩ := by
    apply Subtype.ext
    have he := (extChartAt 𝓘(ℝ,E) x₀).right_inv hz'
    simpa only [modelOpen_extChartAt_apply] using he
  rw [heq]

theorem modelNativeExteriorDerivative_value (U : Opens E) (n : ℕ)
    (α : SmoothForm (M := U) 𝓘(ℝ,E) n) (x : U) :
    exteriorDerivative 𝓘(ℝ,E) α x =
      extDerivWithin (modelNativeFormExtension U n α) U (x : E) := by
  have h := realChartCoefficients_exteriorDerivative 𝓘(ℝ,E) α x (x : E)
    (by rw [modelOpen_extChartAt_target]; exact x.2)
  rw [modelOpen_chartCoefficients_value U (n+1) _ x x x.2,
    modelOpen_extChartAt_target] at h
  have heq : Set.EqOn (chartCoefficients 𝓘(ℝ,E) α x) (modelNativeFormExtension U n α) U := by
    intro z hz
    rw [modelOpen_chartCoefficients_value U n α x z hz]
    exact (modelNativeFormExtension_apply U n α ⟨z,hz⟩).symm
  exact h.trans (extDerivWithin_congr' heq x.2)

theorem modelOpenFormDomainEquiv_d (U : Opens E) (n : ℕ)
    (α : SmoothForm (M := U) 𝓘(ℝ,E) n) :
    exteriorDerivativeOn U.isOpen.uniqueDiffOn n (modelOpenFormDomainEquiv U n α) =
      modelOpenFormDomainEquiv U (n+1) (exteriorDerivative 𝓘(ℝ,E) α) := by
  change (Submodule.Quotient.mk (rawExteriorDerivative U.isOpen.uniqueDiffOn n
    (modelNativeFormToRaw U n α)) : FormOn E U (n+1)) =
      Submodule.Quotient.mk (modelNativeFormToRaw U (n+1) (exteriorDerivative 𝓘(ℝ,E) α))
  apply (class_eq_iff _ _).mpr
  intro x hx
  change extDerivWithin (modelNativeFormExtension U n α) U x =
    modelNativeFormExtension U (n+1) (exteriorDerivative 𝓘(ℝ,E) α) x
  rw [modelNativeFormExtension_apply U (n+1) _ ⟨x,hx⟩]
  exact (modelNativeExteriorDerivative_value U n α ⟨x,hx⟩).symm

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
