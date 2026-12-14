import CodexAIGCSmallContinuousSingularQuasiIso
import CodexAIGCNativeFieldChainDualQuasiIso
import CodexAIGCSmallContinuousSingularCoverRefinement

/-! Actual cover-small cochains compute native continuous singular cohomology.
Both the full-to-small restriction and cover refinement are genuine
quasi-isomorphisms, derived from the proven geometric small-chain theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeSingularCochains
variable {M : Type} [TopologicalSpace M] {J K : Type}
  (U : J → Opens M) (V : K → Opens M)

def smallContinuousSingularCochainRestriction :=
  dualChainMap (smallContinuousSingularChainInclusion (M := M) U)

lemma smallContinuousSingularCochainRestriction_quasiIso
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    QuasiIso (smallContinuousSingularCochainRestriction U) := by
  letI := smallContinuousSingularChainInclusion_quasiIso U hcover
  exact dualChainMap_quasiIso _

lemma smallContinuousSingularRefinementChainMap_inclusion (h : CoverRefines U V) :
    smallContinuousSingularRefinementChainMap U V h ≫
        smallContinuousSingularChainInclusion U =
      smallContinuousSingularChainInclusion V := by
  change ((SSet.chainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map _ ≫
      ((SSet.chainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map _ = _
  rw [← Functor.map_comp, smallContinuousSingularRefinement_inclusion]
  rfl

lemma smallContinuousSingularRefinementChainMap_quasiIso (h : CoverRefines U V)
    (hU : ∀ y : M, ∃ j, y ∈ U j) (hV : ∀ y : M, ∃ k, y ∈ V k) :
    QuasiIso (smallContinuousSingularRefinementChainMap U V h) := by
  letI := smallContinuousSingularChainInclusion_quasiIso U hU
  have hc : QuasiIso (smallContinuousSingularRefinementChainMap U V h ≫
      smallContinuousSingularChainInclusion U) := by
    rw [smallContinuousSingularRefinementChainMap_inclusion]
    exact smallContinuousSingularChainInclusion_quasiIso V hV
  letI := hc
  exact quasiIso_of_comp_right _ (smallContinuousSingularChainInclusion U)

lemma smallContinuousSingularRefinementCochainMap_quasiIso (h : CoverRefines U V)
    (hU : ∀ y : M, ∃ j, y ∈ U j) (hV : ∀ y : M, ∃ k, y ∈ V k) :
    QuasiIso (smallContinuousSingularRefinementCochainMap U V h) := by
  letI := smallContinuousSingularRefinementChainMap_quasiIso U V h hU hV
  exact dualChainMap_quasiIso _

end CodexAIGC.MixedHodge.ContinuousSingular
