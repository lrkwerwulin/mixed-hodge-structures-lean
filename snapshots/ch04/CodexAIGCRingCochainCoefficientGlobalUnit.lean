import CodexAIGCRingCochainSheafCoefficient
import CodexAIGCRingGlobalSheafificationQuasiIso
import CodexAIGCNativeRestrictionGlobalSections

/-! Arbitrary-CommRing coefficient change commutes with the genuine global
sheafification unit. Native sections use the original restriction/sections
isomorphism, with its actual whole-section normalization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace

namespace CodexAIGC.RingCochainCoefficient
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.ContinuousSingular MixedHodge.RingContinuousSingular
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
variable (T : TopCat.{0})

local instance (A : Type) [CommRing A] : (nativeGlobalSections A T).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology T) (ModuleCat.{0} A)).Additive :=
    Functor.additive_of_preserves_binary_products _
  infer_instance

local instance (A : Type) [CommRing A] : (wholeSections T A).PreservesZeroMorphisms := by
  letI : (nativeGlobalSections A T).Additive := by
    unfold nativeGlobalSections
    exact Functor.additive_of_preserves_binary_products _
  exact Functor.preservesZeroMorphisms_of_iso (globalSectionsWholeIso T A)

private abbrev U := (ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℕ)

def wholeSectionsCoefficient : continuousSingularSheafGlobalSectionsComplex R (M := T) ⟶
    (U σ).obj (continuousSingularSheafGlobalSectionsComplex S (M := T)) :=
  ((wholeSections T R).mapHomologicalComplex (.up ℕ)).map (sheafMap σ T)

theorem topUnit_coefficient :
    (singular σ).app (op (TopCat.of (⊤ : Opens T))) ≫
        (U σ).map (continuousSingularTopSheafificationUnit S (M := T)) =
      continuousSingularTopSheafificationUnit R (M := T) ≫ wholeSectionsCoefficient σ T := by
  apply HomologicalComplex.hom_ext
  intro n
  exact (NatTrans.congr_app (sheafDegree_unit σ T n) (op (⊤ : Opens T))).symm

theorem globalUnit_coefficient :
    (singular σ).app (op T) ≫
        (U σ).map (continuousSingularGlobalSheafificationUnit S (M := T)) =
      continuousSingularGlobalSheafificationUnit R (M := T) ≫ wholeSectionsCoefficient σ T := by
  have ht := (singular σ).naturality (continuousTopOpenIso (M := T)).inv.op
  change (continuousSingularTopOpenCochainIso R (M := T)).hom ≫
      (singular σ).app (op (TopCat.of (⊤ : Opens T))) =
    (singular σ).app (op T) ≫
      (U σ).map (continuousSingularTopOpenCochainIso S (M := T)).hom at ht
  unfold continuousSingularGlobalSheafificationUnit
  rw [Functor.map_comp, ← Category.assoc, ← ht, Category.assoc,
    topUnit_coefficient, Category.assoc]

def nativeSectionsCoefficient : nativeContinuousSingularSheafGlobalSectionsComplex R (M := T) ⟶
    (U σ).obj (nativeContinuousSingularSheafGlobalSectionsComplex S (M := T)) :=
  ((nativeGlobalSections R T).mapHomologicalComplex (.up ℕ)).map (sheafMap σ T) ≫
    ((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso T σ) (.up ℕ)).app
      (continuousCochainSheafComplex S T)).hom

theorem nativeSectionsCoefficient_whole :
    nativeSectionsCoefficient σ T ≫
        (U σ).map (nativeContinuousSingularSheafGlobalSectionsIso S (M := T)).hom =
      (nativeContinuousSingularSheafGlobalSectionsIso R (M := T)).hom ≫
        wholeSectionsCoefficient σ T := by
  apply HomologicalComplex.hom_ext
  intro n
  have h := (globalSectionsWholeIso T R).hom.naturality (sheafDegree σ T n)
  let A : ModuleSheaf S T := (continuousCochainSheafComplex S T).X n
  let e := (globalSectionsWholeIso T S).app A
  have hc : (ModuleCat.restrictScalars σ).map
        e.inv ≫ (ModuleCat.restrictScalars σ).map e.hom = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]
  change (nativeGlobalSections R T).map (sheafDegree σ T n) ≫
      (((globalSectionsWholeIso T R).hom.app _ ≫
        (ModuleCat.restrictScalars σ).map e.inv) ≫
          (ModuleCat.restrictScalars σ).map e.hom) =
    (globalSectionsWholeIso T R).hom.app _ ≫ (sheafDegree σ T n).hom.app (op ⊤)
  simp only [Category.assoc, hc, Category.comp_id]
  exact h

theorem nativeGlobalUnit_coefficient :
    (singular σ).app (op T) ≫
        (U σ).map (nativeContinuousSingularGlobalSheafificationUnit S (M := T)) =
      nativeContinuousSingularGlobalSheafificationUnit R (M := T) ≫ nativeSectionsCoefficient σ T := by
  apply (cancel_mono ((U σ).map (nativeContinuousSingularSheafGlobalSectionsIso S (M := T)).hom)).mp
  rw [Category.assoc, ← Functor.map_comp,
    nativeContinuousSingularGlobalSheafificationUnit_whole, Category.assoc,
    nativeSectionsCoefficient_whole, ← Category.assoc,
    nativeContinuousSingularGlobalSheafificationUnit_whole, globalUnit_coefficient]

end CodexAIGC.RingCochainCoefficient

#print axioms CodexAIGC.RingCochainCoefficient.topUnit_coefficient
#print axioms CodexAIGC.RingCochainCoefficient.globalUnit_coefficient
#print axioms CodexAIGC.RingCochainCoefficient.nativeSectionsCoefficient_whole
#print axioms CodexAIGC.RingCochainCoefficient.nativeGlobalUnit_coefficient
