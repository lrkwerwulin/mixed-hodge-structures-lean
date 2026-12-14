import CodexAIGCSmallSmoothSingularChains
import CodexAIGCSmoothSingularMapCochains

/-! On an open contained in one cover member, every actual smooth simplex
is cover-small. The canonical inclusion has a constructed inverse, giving
native simplicial, chain, and dual cochain isomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]
  {J : Type} (U : J → Opens M)

def coverOn (V : Opens M) (j : J) : Opens V :=
  ⟨Subtype.val ⁻¹' (U j), (U j).isOpen.preimage continuous_subtype_val⟩

omit [IsManifold I ∞ M] [I.Boundaryless] in
lemma isCoverSmall_on_member (V : Opens M) (j : J) (hV : V ≤ U j)
    (a : SimplexCategoryᵒᵖ) (σ : (smoothSingularSet (M := V) I).obj a) :
    IsCoverSmall I (coverOn U V) a σ := by
  refine ⟨j, fun x => ?_⟩
  exact hV ((TopCat.toSSetObjEquiv (TopCat.of V) a σ.1) x).property

def smallSmoothSingularOpenInverse (V : Opens M) (j : J) (hV : V ≤ U j) :
    smoothSingularSet (M := V) I ⟶ smallSmoothSingularSet (M := V) I (coverOn U V) where
  app a := ↾fun σ => ⟨σ,isCoverSmall_on_member I U V j hV a σ⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    rfl

def smallSmoothSingularOpenIso (V : Opens M) (j : J) (hV : V ≤ U j) :
    smallSmoothSingularSet (M := V) I (coverOn U V) ≅ smoothSingularSet (M := V) I where
  hom := smallSmoothSingularInclusion I (coverOn U V)
  inv := smallSmoothSingularOpenInverse I U V j hV
  hom_inv_id := by
    ext a σ
    apply Subtype.ext
    rfl
  inv_hom_id := by
    ext a σ
    rfl

def smallSmoothSingularOpenChainIso (V : Opens M) (j : J) (hV : V ≤ U j) :
    smallSmoothSingularChainComplex (M := V) I (coverOn U V) ≅
      smoothSingularChainComplex (M := V) I :=
  ((SSet.chainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).mapIso
    (smallSmoothSingularOpenIso I U V j hV)

def smallSmoothSingularOpenCochainIso (V : Opens M) (j : J) (hV : V ≤ U j) :
    smoothSingularCochainComplex (M := V) I ≅
      dualChainCochainComplex (smallSmoothSingularChainComplex (M := V) I (coverOn U V)) where
  hom := dualChainMap (smallSmoothSingularOpenChainIso I U V j hV).hom
  inv := dualChainMap (smallSmoothSingularOpenChainIso I U V j hV).inv
  hom_inv_id := by
    rw [← dualChainMap_comp, Iso.inv_hom_id, dualChainMap_id]
    rfl
  inv_hom_id := by rw [← dualChainMap_comp, Iso.hom_inv_id, dualChainMap_id]

end CodexAIGC.MixedHodge.SmoothSingular

