import CodexAIGCSmallSmoothSingularChains
import CodexAIGCNativeChainDualCochains

/-! A genuine refinement of open families induces an inclusion of small
simplicial subsets, a native chain map and its contravariant dual cochain map.
This construction does not assert a sheaf condition or a quasi-isomorphism. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {J K : Type}
  (U : J → Opens M) (V : K → Opens M)

def CoverRefines : Prop := ∀ k, ∃ j, V k ≤ U j

lemma isCoverSmall_of_refinement (h : CoverRefines U V)
    (a : SimplexCategoryᵒᵖ) (σ : (smoothSingularSet (M := M) I).obj a)
    (hσ : IsCoverSmall I V a σ) : IsCoverSmall I U a σ := by
  obtain ⟨k, hk⟩ := hσ
  obtain ⟨j, hj⟩ := h k
  exact ⟨j, fun x => hj (hk x)⟩

def smallSmoothSingularRefinement (h : CoverRefines U V) :
    smallSmoothSingularSet I V ⟶ smallSmoothSingularSet I U where
  app a := ↾fun σ => ⟨σ.1, isCoverSmall_of_refinement I U V h a σ.1 σ.2⟩
  naturality _ _ _ := rfl

lemma smallSmoothSingularRefinement_inclusion (h : CoverRefines U V) :
    smallSmoothSingularRefinement I U V h ≫ smallSmoothSingularInclusion I U =
      smallSmoothSingularInclusion I V := rfl

def smallSmoothSingularRefinementChainMap (h : CoverRefines U V) :
    smallSmoothSingularChainComplex I V ⟶ smallSmoothSingularChainComplex I U :=
  SSet.chainComplexMap (smallSmoothSingularRefinement I U V h) (ModuleCat.of ℝ ℝ)

def smallSmoothSingularRefinementCochainMap (h : CoverRefines U V) :
    dualChainCochainComplex (smallSmoothSingularChainComplex I U) ⟶
      dualChainCochainComplex (smallSmoothSingularChainComplex I V) :=
  dualChainMap (smallSmoothSingularRefinementChainMap I U V h)

end CodexAIGC.MixedHodge.SmoothSingular
