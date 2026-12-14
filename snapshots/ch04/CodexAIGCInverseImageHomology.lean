import CodexAIGCPetersSteenbrinkCh04Sec03ComparisonCore
import Mathlib.Topology.Sheaves.Functors

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
namespace CodexAIGC.InverseImageHomology
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)

def complexIso (C : CochainComplex (ModuleSheaf R T) ℤ) :
    inverseImageComplex R f C ≅
      ((TopCat.Sheaf.pullback (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).obj C :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have h : i+1=j := hij
    subst j
    simp only [Iso.refl_hom,Category.id_comp,Category.comp_id,
      Functor.mapHomologicalComplex_obj_d,inverseImageComplex,CochainComplex.of_d])

theorem map_quasiIso {C D : CochainComplex (ModuleSheaf R T) ℤ} (u : C ⟶ D) [QuasiIso u] :
    QuasiIso (inverseImageComplexMap R f u) := by
  let F := TopCat.Sheaf.pullback (ModuleCat R) f
  letI : F.IsLeftAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isLeftAdjoint
  letI : PreservesFiniteLimits F := by
    dsimp [F,TopCat.Sheaf.pullback]
    apply Functor.sheafPullbackConstruction.preservesFiniteLimits
  letI : F.Additive := Functor.additive_of_preserves_binary_products F
  letI : F.PreservesHomology := inferInstance
  letI : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map u) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology u F
  have he : inverseImageComplexMap R f u =
      (complexIso R f C).hom ≫ (F.mapHomologicalComplex (.up ℤ)).map u ≫
        (complexIso R f D).inv := by
    apply HomologicalComplex.hom_ext
    intro n
    change F.map (u.f n) = 𝟙 _ ≫ F.map (u.f n) ≫ 𝟙 _
    simp only [Category.id_comp,Category.comp_id]
  rw [he]
  infer_instance

end CodexAIGC.InverseImageHomology
