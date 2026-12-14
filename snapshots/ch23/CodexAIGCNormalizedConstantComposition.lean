import CodexAIGCPetersSteenbrinkCh04ConstantSheafMaps
import CodexAIGCPetersSteenbrinkCh04DerivedCohomology
import CodexAIGCDirectImageComposition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
namespace CodexAIGC.NormalizedConstantComposition
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
  MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R]

theorem complex_comp {S T B : TopCat} (f : S ⟶ T) (g : T ⟶ B)
    (u_f : constantSheaf R T ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R S))
    (u_g : constantSheaf R B ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) g).obj (constantSheaf R T))
    (u_fg : constantSheaf R B ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) (f ≫ g)).obj (constantSheaf R S))
    (hu : u_fg = u_g ≫ (TopCat.Sheaf.pushforward (ModuleCat R) g).map u_f)
    (v_f : constantComplex R T ⟶ directImageComplex R f (constantComplex R S))
    (v_g : constantComplex R B ⟶ directImageComplex R g (constantComplex R T))
    (v_fg : constantComplex R B ⟶ directImageComplex R (f ≫ g) (constantComplex R S))
    (hf : v_f.f 0 = (singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫ u_f ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) f).map (singleObjXSelf (.up ℤ) 0 (constantSheaf R S)).inv)
    (hg : v_g.f 0 = (singleObjXSelf (.up ℤ) 0 (constantSheaf R B)).hom ≫ u_g ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) g).map (singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).inv)
    (hfg : v_fg.f 0 = (singleObjXSelf (.up ℤ) 0 (constantSheaf R B)).hom ≫ u_fg ≫
      (TopCat.Sheaf.pushforward (ModuleCat R) (f ≫ g)).map (singleObjXSelf (.up ℤ) 0 (constantSheaf R S)).inv) :
    v_fg = v_g ≫ directImageComplexMap R g v_f ≫
      (DirectImageComposition.complexIso R f g (constantComplex R S)).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n = 0
  · subst n
    let Fg : ModuleSheaf R T ⥤ ModuleSheaf R B := TopCat.Sheaf.pushforward (ModuleCat R) g
    let a := singleObjXSelf (.up ℤ) 0 (constantSheaf R S)
    let b := singleObjXSelf (.up ℤ) 0 (constantSheaf R T)
    let c := singleObjXSelf (.up ℤ) 0 (constantSheaf R B)
    simp only [HomologicalComplex.comp_f,DirectImageComposition.complexIso_hom_f,Category.comp_id]
    rw [hfg,hg]
    change c.hom ≫ u_fg ≫ (TopCat.Sheaf.pushforward (ModuleCat R) (f ≫ g)).map a.inv =
      (c.hom ≫ u_g ≫ Fg.map b.inv) ≫ Fg.map (v_f.f 0)
    rw [hf]
    have hb : Fg.map b.inv ≫ Fg.map b.hom = 𝟙 _ := by
      rw [← Fg.map_comp,b.inv_hom_id,Fg.map_id]
    rw [hu]
    simp only [Functor.map_comp,Category.assoc]
    rw [reassoc_of% hb]
    rfl
  · exact (isZero_single_obj_X (.up ℤ) 0 (constantSheaf R B) n hn).eq_of_src _ _

end CodexAIGC.NormalizedConstantComposition
