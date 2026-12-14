import CodexAIGCHolomorphicPullbackSheaf
import CodexAIGCExtendToFunctorMap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.HolomorphicPullbackComplex
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
variable {X Y : AnalyticManifold} (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f)

abbrev push {S T : TopCat} (g : S ⟶ T) : ModuleSheaf ℂ S ⥤ ModuleSheaf ℂ T :=
  TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) g

instance push_zero {S T : TopCat} (g : S ⟶ T) : (push g).PreservesZeroMorphisms where
  map_zero _ _ := rfl

def natMap : holomorphicDeRhamNat Y ⟶
    ((push f).mapHomologicalComplex (.up ℕ)).obj
      (holomorphicDeRhamNat X) :=
  CochainComplex.ofHom (fun p => HolomorphicPullbackSheaf.sheafMap f hf p) (by
    intro p
    simpa only [holomorphicDeRhamNat,CochainComplex.of_d,
      CategoryTheory.Functor.mapHomologicalComplex_obj_d] using (HolomorphicPullbackSheaf.derivative f hf p).symm)

def mappedIso {S T : TopCat} (g : S ⟶ T) (C : CochainComplex (ModuleSheaf ℂ S) ℤ) :
    directImageComplex ℂ g C ≅
      ((push g).mapHomologicalComplex (.up ℤ)).obj C :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have h : i+1=j := hij
    subst j
    simp [directImageComplex,CochainComplex.of.d])

def map : holomorphicDeRham Y ⟶ directImageComplex ℂ f (holomorphicDeRham X) :=
  ExtendToFunctorMap.map (push f)
    (holomorphicDeRhamNat X) ComplexShape.embeddingUpNat (natMap f hf) ≫
      (mappedIso f (holomorphicDeRham X)).inv

theorem map_f (p : ℕ) :
    (map f hf).f (p : ℤ) =
      ((holomorphicDeRhamNat Y).extendXIso ComplexShape.embeddingUpNat rfl).hom ≫
      HolomorphicPullbackSheaf.sheafMap f hf p ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).map
        ((holomorphicDeRhamNat X).extendXIso ComplexShape.embeddingUpNat rfl).inv := by
  calc
    (map f hf).f (p : ℤ) = (ExtendToFunctorMap.map (push f) (holomorphicDeRhamNat X)
        ComplexShape.embeddingUpNat (natMap f hf)).f (ComplexShape.embeddingUpNat.f p) := by
      exact Category.comp_id ((ExtendToFunctorMap.map (push f) (holomorphicDeRhamNat X)
        ComplexShape.embeddingUpNat (natMap f hf)).f (p : ℤ))
    _ = _ := ExtendToFunctorMap.map_f (push f) (holomorphicDeRhamNat X)
      ComplexShape.embeddingUpNat (natMap f hf) p

theorem normalized (p : ℕ) :
    ((holomorphicDeRhamNat Y).extendXIso ComplexShape.embeddingUpNat rfl).inv ≫
      (map f hf).f (p : ℤ) ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).map
        ((holomorphicDeRhamNat X).extendXIso ComplexShape.embeddingUpNat rfl).hom =
      HolomorphicPullbackSheaf.sheafMap f hf p := by
  rw [map_f]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [← CategoryTheory.Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id]
  exact Category.comp_id _

def pushCompositionIso {S T B : TopCat} (g : S ⟶ T) (h : T ⟶ B)
    (C : CochainComplex (ModuleSheaf ℂ S) ℤ) :
    directImageComplex ℂ h (directImageComplex ℂ g C) ≅ directImageComplex ℂ (g ≫ h) C :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have hj : i+1=j := hij
    subst j
    simp [directImageComplex,CochainComplex.of.d]
    rfl)

end CodexAIGC.HolomorphicPullbackComplex
