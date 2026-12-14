import CodexAIGCContinuousSingularSubdivisionHomotopy
import Mathlib.Algebra.Homology.HomologicalComplexAbelian


/-! Cover-small continuous singular simplices form an actual simplicial subset.
Smallness is only a support condition; no subdivision or quasi-isomorphism
of its inclusion is assumed. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable {M : Type} [TopologicalSpace M] {J : Type} (U : J → Opens M)

def IsCoverSmall (a : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj a) : Prop :=
  ∃ j, ∀ x : stdSimplex ℝ (Fin (a.unop.len + 1)),
    (TopCat.toSSetObjEquiv (TopCat.of M) a σ) x ∈ U j

lemma isCoverSmall_map {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    {σ : (TopCat.toSSet.obj (TopCat.of M)).obj a}
    (hσ :IsCoverSmall U a σ) :
   IsCoverSmall U b ((TopCat.toSSet.obj (TopCat.of M)).map f σ) := by
  obtain ⟨j, hj⟩ := hσ
  refine ⟨j, fun x => ?_⟩
  exact hj (stdSimplex.map f.unop x)

def smallContinuousSingularSet : SSet.{0} where
  obj a := {σ : (TopCat.toSSet.obj (TopCat.of M)).obj a //IsCoverSmall U a σ}
  map f := ↾fun σ => ⟨(TopCat.toSSet.obj (TopCat.of M)).map f σ.1,
    isCoverSmall_map U f σ.2⟩
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((TopCat.toSSet.obj (TopCat.of M)).map_id a) σ.1
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((TopCat.toSSet.obj (TopCat.of M)).map_comp f g) σ.1

def smallContinuousSingularInclusion :
    smallContinuousSingularSet (M := M) U ⟶ TopCat.toSSet.obj (TopCat.of M) where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

lemma smallContinuousSingularInclusion_injective (a : SimplexCategoryᵒᵖ) :
    Function.Injective ((smallContinuousSingularInclusion (M := M) U).app a) :=
  Subtype.val_injective

end CodexAIGC.MixedHodge.ContinuousSingular


/-! The native free alternating-face chain complex on cover-small smooth
singular simplices, and its actual inclusion in all continuous singular chains.
Square-zero comes from the simplicial backend, not a subdivision hypothesis. -/
noncomputable section
open scoped Manifold ContDiff Simplicial BigOperators
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable {M : Type} [TopologicalSpace M] {J : Type} (U : J → Opens M)

def smallContinuousSingularChainComplex : ChainComplex (ModuleCat.{0} ℝ) ℕ :=
  (smallContinuousSingularSet (M := M) U).chainComplex (ModuleCat.of ℝ ℝ)

def smallContinuousSingularChainInclusion :
    smallContinuousSingularChainComplex (M := M) U ⟶ continuousSingularChainComplex (M := M) :=
  SSet.chainComplexMap (smallContinuousSingularInclusion (M := M) U) (ModuleCat.of ℝ ℝ)

lemma smallContinuousSingularChainComplex_squared (n : ℕ) :
    (smallContinuousSingularChainComplex (M := M) U).d (n+2) (n+1) ≫
      (smallContinuousSingularChainComplex (M := M) U).d (n+1) n = 0 :=
  (smallContinuousSingularChainComplex (M := M) U).d_comp_d _ _ _

lemma smallContinuousSingularChainInclusion_generator {n : ℕ}
    (σ : (smallContinuousSingularSet (M := M) U).obj
      (Opposite.op (SimplexCategory.mk n))) :
    (smallContinuousSingularSet (M := M) U).ιChainComplex σ ≫
      (smallContinuousSingularChainInclusion (M := M) U).f n =
    (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ.1 :=
  SSet.ι_chainComplexMap_f (smallContinuousSingularSet (M := M) U)
    (TopCat.toSSet.obj (TopCat.of M)) (smallContinuousSingularInclusion (M := M) U)
      (ModuleCat.of ℝ ℝ) σ

end CodexAIGC.MixedHodge.ContinuousSingular


/-! The actual categorical cokernel of the cover-small chain inclusion.
This relative complex is defined without an acyclicity or small-chain
quasi-isomorphism premise. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable {M : Type} [TopologicalSpace M] {J : Type} (U : J → Opens M)

def smallContinuousSingularRelativeComplex : ChainComplex (ModuleCat.{0} ℝ) ℕ :=
  cokernel (smallContinuousSingularChainInclusion (M := M) U)

def smallContinuousSingularRelativeProjection :
    continuousSingularChainComplex (M := M) ⟶
      smallContinuousSingularRelativeComplex (M := M) U :=
  cokernel.π (smallContinuousSingularChainInclusion (M := M) U)

lemma smallContinuousSingularRelativeProjection_comp :
    smallContinuousSingularChainInclusion (M := M) U ≫
      smallContinuousSingularRelativeProjection (M := M) U = 0 :=
  cokernel.condition _

def smallContinuousSingularRelativeDesc
    {D : ChainComplex (ModuleCat.{0} ℝ) ℕ}
    (f : continuousSingularChainComplex (M := M) ⟶ D)
    (hf : smallContinuousSingularChainInclusion (M := M) U ≫ f = 0) :
    smallContinuousSingularRelativeComplex (M := M) U ⟶ D :=
  cokernel.desc (smallContinuousSingularChainInclusion (M := M) U) f hf

lemma smallContinuousSingularRelativeDesc_fac
    {D : ChainComplex (ModuleCat.{0} ℝ) ℕ}
    (f : continuousSingularChainComplex (M := M) ⟶ D)
    (hf : smallContinuousSingularChainInclusion (M := M) U ≫ f = 0) :
    smallContinuousSingularRelativeProjection (M := M) U ≫
      smallContinuousSingularRelativeDesc U f hf = f :=
  cokernel.π_desc _ _ _

end CodexAIGC.MixedHodge.ContinuousSingular




