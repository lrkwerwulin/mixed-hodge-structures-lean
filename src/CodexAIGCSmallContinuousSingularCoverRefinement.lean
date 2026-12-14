import CodexAIGCSmallContinuousSingularChains
import CodexAIGCNativeChainDualCochains
import CodexAIGCContinuousSingularCochainPresheaf

/-! A genuine refinement of open families induces an inclusion of small
simplicial subsets, a native chain map and its contravariant dual cochain map.
This construction does not assert a sheaf condition or a quasi-isomorphism. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeSingularCochains
variable {M : Type} [TopologicalSpace M] {J K : Type}
  (U : J → Opens M) (V : K → Opens M)

abbrev continuousSingularCochainComplex : CochainComplex (ModuleCat.{0} ℝ) ℕ :=
  dualChainCochainComplex (continuousSingularChainComplex (M := M))

def CoverRefines : Prop := ∀ k, ∃ j, V k ≤ U j

lemma iIsCoverSmall_of_refinement (h : CoverRefines U V)
    (a : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj (TopCat.of M)).obj a)
    (hσ :IsCoverSmall V a σ) :IsCoverSmall U a σ := by
  obtain ⟨k, hk⟩ := hσ
  obtain ⟨j, hj⟩ := h k
  exact ⟨j, fun x => hj (hk x)⟩

def smallContinuousSingularRefinement (h : CoverRefines U V) :
    smallContinuousSingularSet V ⟶ smallContinuousSingularSet U where
  app a := ↾fun σ => ⟨σ.1, iIsCoverSmall_of_refinement U V h a σ.1 σ.2⟩
  naturality _ _ _ := rfl

lemma smallContinuousSingularRefinement_inclusion (h : CoverRefines U V) :
    smallContinuousSingularRefinement U V h ≫ smallContinuousSingularInclusion U =
      smallContinuousSingularInclusion V := rfl

def smallContinuousSingularRefinementChainMap (h : CoverRefines U V) :
    smallContinuousSingularChainComplex V ⟶ smallContinuousSingularChainComplex U :=
  SSet.chainComplexMap (smallContinuousSingularRefinement U V h) (ModuleCat.of ℝ ℝ)

def smallContinuousSingularRefinementCochainMap (h : CoverRefines U V) :
    dualChainCochainComplex (smallContinuousSingularChainComplex U) ⟶
      dualChainCochainComplex (smallContinuousSingularChainComplex V) :=
  dualChainMap (smallContinuousSingularRefinementChainMap U V h)

end CodexAIGC.MixedHodge.ContinuousSingular
