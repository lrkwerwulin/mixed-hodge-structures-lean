import CodexAIGCPetersSteenbrinkCh04Sec01LocalStatements
import CodexAIGCNativeSheafCoefficientComplexFunctors
import CodexAIGCExtendToFunctorMap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.ScalarDirectImageComplex
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.NativeModuleSheaves CodexAIGC.MixedHodge.NativeSheafCoefficients
open CodexAIGC.MixedHodge.NativeSheafFilteredComplexData

def iso {R S : Type} [CommRing R] [CommRing S] (phi : R →+* S)
    {T U : TopCat.{0}} (f : T ⟶ U) (C : Complex S T) :
    directImageComplex R f ((restrictComplex T phi).obj C) ≅
      (restrictComplex U phi).obj (directImageComplex S f C) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have hj : i+1=j := hij
    subst j
    simp only [Iso.refl_hom,Category.comp_id,Category.id_comp] <;>
      simp [directImageComplex,CochainComplex.of.d,restrictComplex,
      CategoryTheory.Functor.mapHomologicalComplex_obj_d] <;> rfl)

theorem iso_hom_f {R S : Type} [CommRing R] [CommRing S] (phi : R →+* S)
    {T U : TopCat.{0}} (f : T ⟶ U) (C : Complex S T) (n : ℤ) :
    (iso phi f C).hom.f n = 𝟙 _ := rfl

theorem extension_normalized {A B : Type*} [Category A] [Category B]
    [HasZeroObject A] [HasZeroObject B] [HasZeroMorphisms A] [HasZeroMorphisms B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex B c) (L : HomologicalComplex A c) (e : c.Embedding c')
    (a : K ⟶ (F.mapHomologicalComplex c).obj L) (i : ι) :
    (K.extendXIso e rfl).inv ≫ (ExtendToFunctorMap.map F L e a).f (e.f i) ≫
      F.map (L.extendXIso e rfl).hom = a.f i := by
  rw [ExtendToFunctorMap.map_f]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [← F.map_comp,Iso.inv_hom_id,F.map_id]
  exact Category.comp_id (a.f i)

end CodexAIGC.ScalarDirectImageComplex
