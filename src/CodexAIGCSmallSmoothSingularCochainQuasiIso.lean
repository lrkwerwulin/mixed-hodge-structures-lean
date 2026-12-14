import CodexAIGCSmallSmoothSingularQuasiIso
import CodexAIGCNativeFieldChainDualQuasiIso
import CodexAIGCSmallSmoothSingularCoverRefinement

/-! Actual cover-small cochains compute native smooth singular cohomology.
Both the full-to-small restriction and cover refinement are genuine
quasi-isomorphisms, derived from the proven geometric small-chain theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {J K : Type}
  (U : J → Opens M) (V : K → Opens M)

def smallSmoothSingularCochainRestriction :=
  dualChainMap (smallSmoothSingularChainInclusion (M := M) I U)

lemma smallSmoothSingularCochainRestriction_quasiIso
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    QuasiIso (smallSmoothSingularCochainRestriction I U) := by
  letI := smallSmoothSingularChainInclusion_quasiIso I U hcover
  exact dualChainMap_quasiIso _

lemma smallSmoothSingularRefinementChainMap_inclusion (h : CoverRefines U V) :
    smallSmoothSingularRefinementChainMap I U V h ≫
        smallSmoothSingularChainInclusion I U =
      smallSmoothSingularChainInclusion I V := by
  change ((SSet.chainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map _ ≫
      ((SSet.chainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map _ = _
  rw [← Functor.map_comp, smallSmoothSingularRefinement_inclusion]
  rfl

lemma smallSmoothSingularRefinementChainMap_quasiIso (h : CoverRefines U V)
    (hU : ∀ y : M, ∃ j, y ∈ U j) (hV : ∀ y : M, ∃ k, y ∈ V k) :
    QuasiIso (smallSmoothSingularRefinementChainMap I U V h) := by
  letI := smallSmoothSingularChainInclusion_quasiIso I U hU
  have hc : QuasiIso (smallSmoothSingularRefinementChainMap I U V h ≫
      smallSmoothSingularChainInclusion I U) := by
    rw [smallSmoothSingularRefinementChainMap_inclusion]
    exact smallSmoothSingularChainInclusion_quasiIso I V hV
  letI := hc
  exact quasiIso_of_comp_right _ (smallSmoothSingularChainInclusion I U)

lemma smallSmoothSingularRefinementCochainMap_quasiIso (h : CoverRefines U V)
    (hU : ∀ y : M, ∃ j, y ∈ U j) (hV : ∀ y : M, ∃ k, y ∈ V k) :
    QuasiIso (smallSmoothSingularRefinementCochainMap I U V h) := by
  letI := smallSmoothSingularRefinementChainMap_quasiIso I U V h hU hV
  exact dualChainMap_quasiIso _

end CodexAIGC.MixedHodge.SmoothSingular
