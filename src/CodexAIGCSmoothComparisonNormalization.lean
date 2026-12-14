import CodexAIGCSmoothSectionsModel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.SmoothComparisonNormalization
open MixedHodge MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
local instance (X : AnalyticManifold) : (nativeGlobalSections ℂ X.space).Additive :=
  Functor.additive_of_preserves_binary_products _

def constantAugmentation (X : AnalyticManifold) : constantPlus ℂ X.space ⟶ smoothSheafPlus X :=
  ObjectProperty.homMk (constantSmoothAugmentation X)

instance constantAugmentation_quasiIso (X : AnalyticManifold) :
    QuasiIso (constantAugmentation X).hom := constantSmoothAugmentation_quasiIso X

theorem comparison_to_hyper (X : AnalyticManifold) (n : ℤ) :
    ModuleCat.ofHom (deRhamComparison X n).toLinearMap ≫
      (hypercohomologyComparisonFunctor X.space ℂ n).map (constantAugmentation X) =
    homologyMap (smoothToGodement X) n ≫ (godementHyperIso X (smoothSheafPlus X) n).hom := by
  let a := constantAugmentation X
  let F := hypercohomologyComparisonFunctor X.space ℂ n
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)
  letI : IsIso (W.Q.map a) := Localization.inverts W.Q W a (constantAugmentation_quasiIso X)
  letI : IsIso (F.map a) := by
    dsimp only [F,hypercohomologyComparisonFunctor,Functor.comp_map]
    infer_instance
  let eA := LinearEquiv.ofBijective (F.map a).hom (asIso (F.map a)).toLinearEquiv.bijective
  have he := (Classical.choose_spec (exists_deRhamComparison X n)).1
  change (deRhamComparison X n).toLinearMap =
    eA.symm.toLinearMap.comp ((godementHyperIso X (smoothSheafPlus X) n).hom.hom.comp
      (homologyMap (smoothToGodement X) n).hom) at he
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change eA (deRhamComparison X n x) =
    (godementHyperIso X (smoothSheafPlus X) n).hom ((homologyMap (smoothToGodement X) n) x)
  have hx := LinearMap.congr_fun he x
  change deRhamComparison X n x =
    eA.symm ((godementHyperIso X (smoothSheafPlus X) n).hom ((homologyMap (smoothToGodement X) n) x)) at hx
  rw [hx,eA.apply_symm_apply]

theorem acyclic_godement_square (X : AnalyticManifold) (n : ℤ) :
    (nativeAcyclicHypercohomologyComputedIso ℂ X.space (smoothSheafPlus X)
      (SmoothSectionsModel.acyclic X) n).hom ≫
        homologyMap (((nativeGlobalSections ℂ X.space).mapHomologicalComplex (.up ℤ)).map
          ((nativeBoundedGodementTotalAugmentation ℂ X.space).app (smoothSheafPlus X)).hom) n =
    (nativeGodementHypercohomologyComputedIso ℂ X.space (smoothSheafPlus X) n).hom := by
  exact (nativeAcyclicHypercohomologyComputedIso_naturality ℂ X.space
    ((nativeBoundedGodementTotalAugmentation ℂ X.space).app (smoothSheafPlus X))
    (SmoothSectionsModel.acyclic X) (nativeBoundedGodementTotalTerm_acyclic ℂ X.space (smoothSheafPlus X)) n).symm

theorem comparison_computed (X : AnalyticManifold) (n : ℤ) :
    ModuleCat.ofHom (deRhamComparison X n).toLinearMap ≫
      (hypercohomologyComparisonFunctor X.space ℂ n).map (constantAugmentation X) =
    homologyMap (SmoothSectionsModel.unit X) n ≫
      (nativeAcyclicHypercohomologyComputedIso ℂ X.space (smoothSheafPlus X)
        (SmoothSectionsModel.acyclic X) n).inv := by
  let E := nativeAcyclicHypercohomologyComputedIso ℂ X.space (smoothSheafPlus X)
    (SmoothSectionsModel.acyclic X) n
  let G := nativeGodementHypercohomologyComputedIso ℂ X.space (smoothSheafPlus X) n
  let h := homologyMap (((nativeGlobalSections ℂ X.space).mapHomologicalComplex (.up ℤ)).map
    ((nativeBoundedGodementTotalAugmentation ℂ X.space).app (smoothSheafPlus X)).hom) n
  have hh : E.hom ≫ h = G.hom := acyclic_godement_square X n
  have hi : h ≫ G.inv = E.inv := by
    apply (cancel_epi E.hom).mp
    rw [← Category.assoc,hh,G.hom_inv_id,E.hom_inv_id]
  rw [comparison_to_hyper,SmoothSectionsModel.factor,homologyMap_comp]
  change (homologyMap (SmoothSectionsModel.unit X) n ≫ h) ≫ G.inv =
    homologyMap (SmoothSectionsModel.unit X) n ≫ E.inv
  rw [Category.assoc,hi]

end CodexAIGC.SmoothComparisonNormalization
