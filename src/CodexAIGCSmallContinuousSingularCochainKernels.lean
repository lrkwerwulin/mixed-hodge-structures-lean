import CodexAIGCNativeModuleCochainSubcomplex
import CodexAIGCSmallContinuousSingularCochainQuasiIso
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Actual full-to-small cochain restriction is surjective in every
term, and its actual kernel cochain complex is acyclic for a cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeSingularCochains NativeModuleCochainSubcomplex
variable {M : Type} [TopologicalSpace M] {J K : Type}
  (U : J → Opens M) (V : K → Opens M)

instance smallContinuousSingularCochainRestriction_term_epi (n : ℕ) :
    Epi ((smallContinuousSingularCochainRestriction (M := M) U).f n) := by
  rw [ModuleCat.epi_iff_surjective]
  change Function.Surjective ((smallContinuousSingularChainInclusion U).f n).hom.dualMap
  apply LinearMap.dualMap_surjective_of_injective
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

instance smallContinuousSingularCochainRestriction_epi :
    Epi (smallContinuousSingularCochainRestriction (M := M) U) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  infer_instance

lemma smallContinuousSingularCochainKernel_acyclic
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    (kernelComplex (smallContinuousSingularCochainRestriction (M := M) U)).Acyclic := by
  letI := smallContinuousSingularCochainRestriction_quasiIso U hcover
  exact kernelComplex_acyclic _

lemma smallContinuousSingularCochainRestriction_refinement (h : CoverRefines U V) :
    smallContinuousSingularCochainRestriction (M := M) U ≫
      smallContinuousSingularRefinementCochainMap U V h =
        smallContinuousSingularCochainRestriction V := by
  change dualChainMap (smallContinuousSingularChainInclusion U) ≫
    dualChainMap (smallContinuousSingularRefinementChainMap U V h) = _
  rw [←dualChainMap_comp,smallContinuousSingularRefinementChainMap_inclusion]
  rfl

lemma smallContinuousSingularCochainKernel_refinement (h : CoverRefines U V) (n : ℕ) :
    kernelTerms (smallContinuousSingularCochainRestriction (M := M) U) n ≤
      kernelTerms (smallContinuousSingularCochainRestriction V) n := by
  intro x hx
  change ((smallContinuousSingularCochainRestriction U).f n) x = 0 at hx
  change ((smallContinuousSingularCochainRestriction V).f n) x = 0
  have he := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (smallContinuousSingularCochainRestriction_refinement U V h)) x
  change ((smallContinuousSingularRefinementCochainMap U V h).f n)
      (((smallContinuousSingularCochainRestriction U).f n) x) =
    ((smallContinuousSingularCochainRestriction V).f n) x at he
  rw [←he,hx,map_zero]

end CodexAIGC.MixedHodge.ContinuousSingular