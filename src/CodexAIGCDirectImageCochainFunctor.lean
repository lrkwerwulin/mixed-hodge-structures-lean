import CodexAIGCKInjectiveFunctorQuasiIso
import CodexAIGCPetersSteenbrinkCh04DerivedCohomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.DirectImageCochainFunctor
open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
local instance : (TopCat.Sheaf.pushforward (ModuleCat R) f).Additive where
  map_add := by intros; rfl

def functor : CochainComplex (ModuleSheaf R S) ℤ ⥤ CochainComplex (ModuleSheaf R T) ℤ where
  obj := directImageComplex R f
  map := directImageComplexMap R f
  map_id := by
    intro C
    apply HomologicalComplex.hom_ext
    intro n
    exact (TopCat.Sheaf.pushforward (ModuleCat R) f).map_id (C.X n)
  map_comp := by
    intro C D E u v
    apply HomologicalComplex.hom_ext
    intro n
    exact (TopCat.Sheaf.pushforward (ModuleCat R) f).map_comp (u.f n) (v.f n)

def nativeIso (C : CochainComplex (ModuleSheaf R S) ℤ) : directImageComplex R f C ≅
    (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj C) :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have hij' : i+1=j := hij
    subst j
    simp only [Iso.refl_hom,Category.comp_id,Category.id_comp,
      CategoryTheory.Functor.mapHomologicalComplex_obj_d,directImageComplex,CochainComplex.of_d])

theorem nativeIso_naturality {C D : CochainComplex (ModuleSheaf R S) ℤ} (u : C ⟶ D) :
    directImageComplexMap R f u ≫ (nativeIso R f D).hom =
      (nativeIso R f C).hom ≫ (((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map u) := by
  apply HomologicalComplex.hom_ext
  intro n
  change (TopCat.Sheaf.pushforward (ModuleCat R) f).map (u.f n) ≫ 𝟙 _ =
    𝟙 _ ≫ (TopCat.Sheaf.pushforward (ModuleCat R) f).map (u.f n)
  simp

theorem map_quasiIso {C D : CochainComplex (ModuleSheaf R S) ℤ}
    [C.IsKInjective] [D.IsKInjective] (u : C ⟶ D) [QuasiIso u] :
    QuasiIso (directImageComplexMap R f u) := by
  let F := (TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)
  haveI : QuasiIso (F.map u) := KInjectiveFunctorQuasiIso.map (TopCat.Sheaf.pushforward (ModuleCat R) f) u
  haveI : QuasiIso (directImageComplexMap R f u ≫ (nativeIso R f D).hom) := by
    rw [nativeIso_naturality R f u]
    infer_instance
  exact quasiIso_of_comp_right (directImageComplexMap R f u) (nativeIso R f D).hom

end CodexAIGC.DirectImageCochainFunctor
