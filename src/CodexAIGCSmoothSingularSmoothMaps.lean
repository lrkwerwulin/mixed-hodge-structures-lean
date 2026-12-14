import CodexAIGCSmoothSingularSimplicialSet

/-! Actual smooth manifold maps preserve the neighborhood definition of
smooth singular simplices and give native simplicial maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)

def ExtendedSimplex.postcompose {n : ℕ} (s : ExtendedSimplex (M := M) I n)
    (f : M → N) (hf : ContMDiff I J ∞ f) : ExtendedSimplex (M := N) J n where
  neighborhood := s.neighborhood
  contains := s.contains
  extension := f ∘ s.extension
  smooth := hf.comp s.smooth

lemma ExtendedSimplex.postcompose_singularSimplex {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (f : M → N) (hf : ContMDiff I J ∞ f) :
    (s.postcompose I J f hf).singularSimplex J =
      (TopCat.toSSet.map (TopCat.ofHom ⟨f,hf.continuous⟩)).app
        (op (SimplexCategory.mk n)) (s.singularSimplex I) := by
  rfl

lemma isSmoothSingular_postcompose (f : M → N) (hf : ContMDiff I J ∞ f)
    (a : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj a)
    (hσ : IsSmoothSingular I a σ) :
    IsSmoothSingular J a
      ((TopCat.toSSet.map (TopCat.ofHom ⟨f,hf.continuous⟩)).app a σ) := by
  obtain ⟨s,rfl⟩ := hσ
  exact ⟨s.postcompose I J f hf,s.postcompose_singularSimplex I J f hf⟩

def smoothSingularMap (f : M → N) (hf : ContMDiff I J ∞ f) :
    smoothSingularSet (M := M) I ⟶ smoothSingularSet (M := N) J where
  app a := ↾fun σ =>
    ⟨(TopCat.toSSet.map (TopCat.ofHom ⟨f,hf.continuous⟩)).app a σ.1,
      isSmoothSingular_postcompose I J f hf a σ.1 σ.2⟩
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      ((TopCat.toSSet.map (TopCat.ofHom ⟨f,hf.continuous⟩)).naturality g) σ.1

lemma smoothSingularMap_inclusion (f : M → N) (hf : ContMDiff I J ∞ f) :
    smoothSingularMap I J f hf ≫ smoothSingularInclusion J =
      smoothSingularInclusion I ≫
        TopCat.toSSet.map (TopCat.ofHom ⟨f,hf.continuous⟩) := by
  rfl

lemma ExtendedSimplex.postcompose_smoothSimplex {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (f : M → N) (hf : ContMDiff I J ∞ f) :
    (s.postcompose I J f hf).smoothSimplex =
      (smoothSingularMap I J f hf).app (op (SimplexCategory.mk n)) s.smoothSimplex := by
  apply Subtype.ext
  exact s.postcompose_singularSimplex I J f hf

lemma smoothSingularMap_id :
    smoothSingularMap (M := M) I I id contMDiff_id = 𝟙 (smoothSingularSet I) := by
  ext a σ
  rfl

section Composition
variable {P Q T : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace Q] [TopologicalSpace T] [ChartedSpace Q T]
  (K : ModelWithCorners ℝ P Q)

lemma smoothSingularMap_comp (f : M → N) (hf : ContMDiff I J ∞ f)
    (g : N → T) (hg : ContMDiff J K ∞ g) :
    smoothSingularMap I K (g ∘ f) (hg.comp hf) =
      smoothSingularMap I J f hf ≫ smoothSingularMap J K g hg := by
  ext a σ
  rfl

end Composition

end CodexAIGC.MixedHodge.SmoothSingular
