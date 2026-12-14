import CodexAIGCSmoothSingularSimplexRestriction

/-! Smooth singular simplices are native continuous singular simplices
which admit an actual smooth-neighborhood extension. The subtype remembers
no chosen extension, so all simplicial identities follow from the native
singular set through injectivity of the forgetful inclusion. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def IsSmoothSingular (a : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj a) : Prop :=
  ∃ s : ExtendedSimplex (M := M) I a.unop.len, s.singularSimplex = σ

theorem isSmoothSingular_map {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    {σ : (TopCat.toSSet.obj (TopCat.of M)).obj a}
    (hσ : IsSmoothSingular (M := M) I a σ) :
    IsSmoothSingular (M := M) I b ((TopCat.toSSet.obj (TopCat.of M)).map f σ) := by
  obtain ⟨s,rfl⟩ := hσ
  exact ⟨s.restrict f.unop, s.restrict_singularSimplex f.unop⟩

def smoothSingularSet : SSet.{0} where
  obj a := {σ : (TopCat.toSSet.obj (TopCat.of M)).obj a //
    IsSmoothSingular (M := M) I a σ}
  map f := ↾fun σ => ⟨(TopCat.toSSet.obj (TopCat.of M)).map f σ.1,
    isSmoothSingular_map I f σ.2⟩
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

def smoothSingularInclusion :
    smoothSingularSet (M := M) I ⟶ TopCat.toSSet.obj (TopCat.of M) where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

theorem smoothSingularInclusion_injective (a : SimplexCategoryᵒᵖ) :
    Function.Injective ((smoothSingularInclusion (M := M) I).app a) :=
  Subtype.val_injective

variable {I}

def ExtendedSimplex.smoothSimplex {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) :
    (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)) :=
  ⟨s.singularSimplex, s, rfl⟩

theorem ExtendedSimplex.smoothSimplex_restrict {m n : ℕ}
    (s : ExtendedSimplex (M := M) I n)
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    (s.restrict f).smoothSimplex =
      (smoothSingularSet (M := M) I).map f.op s.smoothSimplex := by
  apply Subtype.ext
  exact s.restrict_singularSimplex f

end CodexAIGC.MixedHodge.SmoothSingular
