import CodexAIGCCoefficientAugmentationRawRealization

/-! Prepared: nested mapping retains the full raw diagram, while its actual
realization agrees with mapping by the composite functor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Comparison.PseudoMorphism
open CategoryTheory Comparison
universe u v u' v' u'' v'' u''' v'''
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E] {A : Type u'''} [Category.{v'''} A]
  {W : MorphismProperty C} {V : MorphismProperty D} {U : MorphismProperty E}

theorem realize_nested_map (F : C ⥤ D) (G : D ⥤ E)
    (hF : ∀ {X Y} (f : X ⟶ Y), W f → V (F.map f))
    (hG : ∀ {X Y} (f : X ⟶ Y), V f → U (G.map f))
    (H : E ⥤ A) (hH : U.IsInvertedBy H)
    {X Y : C} (p : PseudoMorphism W X Y) :
    ((p.map F hF).map G hG).realize H hH =
      (p.map (F ⋙ G) (fun f hf => hG (F.map f) (hF f hf))).realize H hH := by
  let hGH : V.IsInvertedBy (G ⋙ H) := by
    intro X Y f hf
    exact hH (G.map f) (hG f hf)
  let hFGH : W.IsInvertedBy (F ⋙ G ⋙ H) := by
    intro X Y f hf
    exact hGH (F.map f) (hF f hf)
  rw [realize_map G hG H hH hGH,
    realize_map F hF (G ⋙ H) hGH hFGH,
    realize_map (F ⋙ G) (fun f hf => hG (F.map f) (hF f hf)) H hH hFGH]
  rfl

end CodexAIGC.MixedHodge.Comparison.PseudoMorphism
