import CodexAIGCComparisonNaturality

/-! Realizing an actual comparison chain commutes with functors and natural
transformations, including the genuine inverted arrows in its tail. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v u' v' u'' v''
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E] {W : MorphismProperty C}

namespace Chain
theorem toIso_postcomp (F : C ⥤ D) (hF : W.IsInvertedBy F) (G : D ⥤ E)
    {s : Shape} {X Y : C} (c : Chain W s X Y)
    (hGF : W.IsInvertedBy (F ⋙ G)) :
    G.map (c.toIso F hF).hom = (c.toIso (F ⋙ G) hGF).hom := by
  induction c with
  | nil X =>
    change G.map (𝟙 (F.obj X)) = 𝟙 (G.obj (F.obj X))
    exact G.map_id _
  | @forward s X M Y f hf tail ih =>
    letI : IsIso (F.map f) := hF f hf
    change G.map (F.map f ≫ (tail.toIso F hF).hom) =
      G.map (F.map f) ≫ (tail.toIso (F ⋙ G) hGF).hom
    rw [CategoryTheory.Functor.map_comp, ih]
  | @backward s X M Y f hf tail ih =>
    letI : IsIso (F.map f) := hF f hf
    change G.map (inv (F.map f) ≫ (tail.toIso F hF).hom) =
      inv (G.map (F.map f)) ≫ (tail.toIso (F ⋙ G) hGF).hom
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_inv, ih]

theorem toIso_naturality {F G : C ⥤ D} (τ : F ⟶ G)
    (hF : W.IsInvertedBy F) (hG : W.IsInvertedBy G)
    {s : Shape} {X Y : C} (c : Chain W s X Y) :
    τ.app X ≫ (c.toIso G hG).hom = (c.toIso F hF).hom ≫ τ.app Y := by
  induction c with
  | nil X => simp [toIso]
  | @forward s X M Y f hf tail ih =>
    letI : IsIso (F.map f) := hF f hf
    letI : IsIso (G.map f) := hG f hf
    change τ.app X ≫ (G.map f ≫ (tail.toIso G hG).hom) =
      (F.map f ≫ (tail.toIso F hF).hom) ≫ τ.app Y
    rw [← Category.assoc, ← τ.naturality f, Category.assoc, ih]
    exact (Category.assoc _ _ _).symm
  | @backward s X M Y f hf tail ih =>
    letI : IsIso (F.map f) := hF f hf
    letI : IsIso (G.map f) := hG f hf
    have hinv : τ.app X ≫ inv (G.map f) = inv (F.map f) ≫ τ.app M := by
      apply (cancel_epi (F.map f)).mp
      calc
        _ = τ.app M := by rw [← Category.assoc, τ.naturality f]; simp
        _ = _ := by simp
    change τ.app X ≫ (inv (G.map f) ≫ (tail.toIso G hG).hom) =
      (inv (F.map f) ≫ (tail.toIso F hF).hom) ≫ τ.app Y
    rw [← Category.assoc,hinv,Category.assoc,ih]
    exact (Category.assoc _ _ _).symm
end Chain

namespace PseudoMorphism
theorem realize_postcomp {X Y : C} (p : PseudoMorphism W X Y)
    (F : C ⥤ D) (hF : W.IsInvertedBy F) (G : D ⥤ E)
    (hGF : W.IsInvertedBy (F ⋙ G)) :
    G.map (p.realize F hF) = p.realize (F ⋙ G) hGF := by
  unfold realize
  rw [CategoryTheory.Functor.map_comp, Chain.toIso_postcomp F hF G p.tail hGF]
  rfl

theorem realize_naturality {X Y : C} (p : PseudoMorphism W X Y)
    {F G : C ⥤ D} (τ : F ⟶ G) (hF : W.IsInvertedBy F) (hG : W.IsInvertedBy G) :
    τ.app X ≫ p.realize G hG = p.realize F hF ≫ τ.app Y := by
  unfold realize
  rw [← Category.assoc,← τ.naturality p.first, Category.assoc,
    Chain.toIso_naturality τ hF hG p.tail]
  exact (Category.assoc _ _ _).symm
end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison
