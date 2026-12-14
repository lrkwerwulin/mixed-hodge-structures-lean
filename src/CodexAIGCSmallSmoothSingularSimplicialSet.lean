import CodexAIGCSmoothSingularChainComplex

/-! Cover-small smooth singular simplices form an actual simplicial subset.
Smallness is only a support condition; no subdivision or quasi-isomorphism
of its inclusion is assumed. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {J : Type} (U : J → Opens M)

def IsCoverSmall (a : SimplexCategoryᵒᵖ)
    (σ : (smoothSingularSet (M := M) I).obj a) : Prop :=
  ∃ j, ∀ x : stdSimplex ℝ (Fin (a.unop.len + 1)),
    (TopCat.toSSetObjEquiv (TopCat.of M) a σ.1) x ∈ U j

lemma isCoverSmall_map {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    {σ : (smoothSingularSet (M := M) I).obj a}
    (hσ : IsCoverSmall I U a σ) :
    IsCoverSmall I U b ((smoothSingularSet (M := M) I).map f σ) := by
  obtain ⟨j, hj⟩ := hσ
  refine ⟨j, fun x => ?_⟩
  exact hj (stdSimplex.map f.unop x)

def smallSmoothSingularSet : SSet.{0} where
  obj a := {σ : (smoothSingularSet (M := M) I).obj a // IsCoverSmall I U a σ}
  map f := ↾fun σ => ⟨(smoothSingularSet (M := M) I).map f σ.1,
    isCoverSmall_map I U f σ.2⟩
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((smoothSingularSet (M := M) I).map_id a) σ.1
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((smoothSingularSet (M := M) I).map_comp f g) σ.1

def smallSmoothSingularInclusion :
    smallSmoothSingularSet (M := M) I U ⟶ smoothSingularSet (M := M) I where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

lemma smallSmoothSingularInclusion_injective (a : SimplexCategoryᵒᵖ) :
    Function.Injective ((smallSmoothSingularInclusion (M := M) I U).app a) :=
  Subtype.val_injective

end CodexAIGC.MixedHodge.SmoothSingular
