import CodexAIGCModelOpenFormExteriorDerivative
import CodexAIGCLocalTranslatedPoincare
import CodexAIGCManifoldTopOpenFormEquiv

/-! Actual primitives for native forms on star-convex model opens and on
the entire finite-dimensional real model space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open LocalDifferentialForms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem modelOpenClosedForm_exact (U : Opens E) (a : E)
    (hstar : StarConvex ℝ a (U : Set E)) (n : ℕ)
    (α : SmoothForm (M := U) 𝓘(ℝ,E) (n+1))
    (hclosed : exteriorDerivative 𝓘(ℝ,E) α = 0) :
    ∃ β : SmoothForm (M := U) 𝓘(ℝ,E) n,
      exteriorDerivative 𝓘(ℝ,E) β = α := by
  let L (m : ℕ) := modelOpenFormDomainEquiv U m
  have hα : exteriorDerivativeOn U.isOpen.uniqueDiffOn (n+1) (L (n+1) α) = 0 := by
    rw [modelOpenFormDomainEquiv_d,hclosed,map_zero]
  obtain ⟨β,hβ⟩ := formOn_starConvex_poincare U.isOpen a hstar n (L (n+1) α) hα
  refine ⟨(L n).symm β,?_⟩
  apply (L (n+1)).injective
  rw [←modelOpenFormDomainEquiv_d]
  change exteriorDerivativeOn U.isOpen.uniqueDiffOn n ((L n) ((L n).symm β)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact hβ

theorem euclideanClosedForm_exact (n : ℕ)
    (α : SmoothForm (M := E) 𝓘(ℝ,E) (n+1))
    (hclosed : exteriorDerivative 𝓘(ℝ,E) α = 0) :
    ∃ β : SmoothForm (M := E) 𝓘(ℝ,E) n,
      exteriorDerivative 𝓘(ℝ,E) β = α := by
  let L (m : ℕ) := manifoldTopOpenFormEquiv (M := E) 𝓘(ℝ,E) m
  let αU := (L (n+1)).symm α
  have hαU : exteriorDerivative 𝓘(ℝ,E) αU = 0 := by
    apply (L (n+2)).injective
    rw [manifoldTopOpenFormEquiv_exteriorDerivative]
    change exteriorDerivative 𝓘(ℝ,E) ((L (n+1)) ((L (n+1)).symm α)) = _
    rw [LinearEquiv.apply_symm_apply,hclosed,map_zero]
  obtain ⟨β,hβ⟩ := modelOpenClosedForm_exact (⊤ : Opens E) 0
    (starConvex_univ 0) n αU hαU
  refine ⟨L n β,?_⟩
  rw [←manifoldTopOpenFormEquiv_exteriorDerivative,hβ]
  exact (L (n+1)).apply_symm_apply α

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
