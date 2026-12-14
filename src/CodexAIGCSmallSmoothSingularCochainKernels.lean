import CodexAIGCNativeModuleCochainSubcomplex
import CodexAIGCSmallSmoothSingularCochainQuasiIso
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Actual full-to-small cochain restriction is surjective in every
term, and its actual kernel cochain complex is acyclic for a cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains NativeModuleCochainSubcomplex
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {J K : Type}
  (U : J → Opens M) (V : K → Opens M)

instance smallSmoothSingularCochainRestriction_term_epi (n : ℕ) :
    Epi ((smallSmoothSingularCochainRestriction (M := M) I U).f n) := by
  rw [ModuleCat.epi_iff_surjective]
  change Function.Surjective ((smallSmoothSingularChainInclusion I U).f n).hom.dualMap
  apply LinearMap.dualMap_surjective_of_injective
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

instance smallSmoothSingularCochainRestriction_epi :
    Epi (smallSmoothSingularCochainRestriction (M := M) I U) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  infer_instance

lemma smallSmoothSingularCochainKernel_acyclic
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    (kernelComplex (smallSmoothSingularCochainRestriction (M := M) I U)).Acyclic := by
  letI := smallSmoothSingularCochainRestriction_quasiIso I U hcover
  exact kernelComplex_acyclic _

lemma smallSmoothSingularCochainRestriction_refinement (h : CoverRefines U V) :
    smallSmoothSingularCochainRestriction (M := M) I U ≫
      smallSmoothSingularRefinementCochainMap I U V h =
        smallSmoothSingularCochainRestriction I V := by
  change dualChainMap (smallSmoothSingularChainInclusion I U) ≫
    dualChainMap (smallSmoothSingularRefinementChainMap I U V h) = _
  rw [←dualChainMap_comp,smallSmoothSingularRefinementChainMap_inclusion]
  rfl

lemma smallSmoothSingularCochainKernel_refinement (h : CoverRefines U V) (n : ℕ) :
    kernelTerms (smallSmoothSingularCochainRestriction (M := M) I U) n ≤
      kernelTerms (smallSmoothSingularCochainRestriction I V) n := by
  intro x hx
  change ((smallSmoothSingularCochainRestriction I U).f n) x = 0 at hx
  change ((smallSmoothSingularCochainRestriction I V).f n) x = 0
  have he := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (smallSmoothSingularCochainRestriction_refinement I U V h)) x
  change ((smallSmoothSingularRefinementCochainMap I U V h).f n)
      (((smallSmoothSingularCochainRestriction I U).f n) x) =
    ((smallSmoothSingularCochainRestriction I V).f n) x at he
  rw [←he,hx,map_zero]

end CodexAIGC.MixedHodge.SmoothSingular