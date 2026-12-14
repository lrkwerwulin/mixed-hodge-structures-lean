import CodexAIGCDirectImageComposition

/-!
# Naturality of the actual direct-image composition and equality transport

The two proofs are extracted unchanged from the continuation's augmentation
candidate, so ordinary geometric squares can use them without importing
Chapter V derived beta definitions. The chosen spatial maps are unchanged.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace DirectImageCoherence

/-- Equality of the actual spatial maps transports their complex maps
naturally.  This is equality elimination, not an extra coherence axiom. -/
@[reassoc]
theorem transport_naturality (R : Type) [CommRing R]
    {S T : TopCat} {f g : S ⟶ T} (h : f = g)
    {K L : CochainComplex (ModuleSheaf R S) ℤ} (u : K ⟶ L) :
    eqToHom (congrArg (fun a => directImageComplex R a K) h) ≫
        directImageComplexMap R g u =
      directImageComplexMap R f u ≫
        eqToHom (congrArg (fun a => directImageComplex R a L) h) := by
  subst g
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Push a specified augmentation square to a common base and use the
actual composition and equality identifications at its endpoint. -/
theorem push_square (R : Type) [CommRing R]
    {S T B : TopCat} (f : S ⟶ T) (a : T ⟶ B) (b : S ⟶ B)
    (h : f ≫ a = b)
    {K K' : CochainComplex (ModuleSheaf R T) ℤ}
    {L L' : CochainComplex (ModuleSheaf R S) ℤ}
    (u : K ⟶ directImageComplex R f L)
    (v : K' ⟶ directImageComplex R f L')
    (eK : K ⟶ K') (eL : L ⟶ L')
    (hs : eK ≫ v = u ≫ directImageComplexMap R f eL) :
    (directImageComplexMap R a u ≫
        (CodexAIGC.DirectImageComposition.complexIso R f a L).hom ≫
        eqToHom (congrArg (fun c => directImageComplex R c L) h)) ≫
        directImageComplexMap R b eL =
      directImageComplexMap R a eK ≫
        (directImageComplexMap R a v ≫
          (CodexAIGC.DirectImageComposition.complexIso R f a L').hom ≫
          eqToHom (congrArg (fun c => directImageComplex R c L') h)) := by
  have hn := CodexAIGC.DirectImageComposition.complexIso_naturality R f a eL
  have hp := congrArg (fun t => directImageComplexMap R a t) hs
  rw [CodexAIGC.DirectImageComposition.map_comp,
    CodexAIGC.DirectImageComposition.map_comp] at hp
  simp only [Category.assoc]
  rw [transport_naturality R h eL]
  rw [← Category.assoc (CodexAIGC.DirectImageComposition.complexIso R f a L).hom,
    ← hn]
  simpa only [Category.assoc] using
    congrArg (fun t => t ≫
      (CodexAIGC.DirectImageComposition.complexIso R f a L').hom ≫
      eqToHom (congrArg (fun c => directImageComplex R c L') h)) hp.symm

end DirectImageCoherence
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DirectImageCoherence.transport_naturality
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DirectImageCoherence.push_square
