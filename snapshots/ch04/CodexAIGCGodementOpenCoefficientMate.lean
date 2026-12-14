import CodexAIGCOrdinaryGodementCoefficientMate
import CodexAIGCDirectImageCoefficientSections
import CodexAIGCRingAcyclicScalarMateSections
import CodexAIGCRestrictionAcyclicity

/-! The chapter's canonical identification with the complement's ordinary
cohomology intertwines the actual Godement and ordinary coefficient mates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.GodementOpenCoefficientMate

open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04 RingScalarMateSections

variable {R : Type} [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (σ : R →+* ℂ) (hσ : σ.Flat)

local instance : (ModuleCat.restrictScalars σ).PreservesHomology :=
  ((Functor.exact_tfae (ModuleCat.restrictScalars σ)).out 3 2).mp
    (show PreservesFiniteLimits (ModuleCat.restrictScalars σ) ∧
      PreservesFiniteColimits (ModuleCat.restrictScalars σ) from ⟨inferInstance, inferInstance⟩)

local instance (A : Type) [CommRing A] (T : TopCat.{0}) :
    (nativeGlobalSections A T).PreservesZeroMorphisms :=
  letI : (nativeGlobalSections A T).Additive := Functor.additive_of_preserves_binary_products _
  inferInstance

private abbrev complement := TopCat.of D.openComplement

private abbrev localCoefficient :=
  OrdinaryGodementCoefficientMate.coefficient (complement D) σ

private abbrev globalCoefficient :
    godementDirectImagePlus R D ⟶ restrictPlus X.space σ (godementDirectImagePlus ℂ D) :=
  ObjectProperty.homMk (godementCoefficient D σ)

private def sectionPull (A : Type) [CommRing A] :=
  (globalPushforwardComplexIso A D.inclusion (godementConstantPlus A (complement D)).obj).hom

theorem sections_square :
    sectionPull D R ≫ sourceLinearSectionsMap (complement D) σ (localCoefficient D σ) =
    sourceLinearSectionsMap X.space σ (globalCoefficient D σ) ≫
      ((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).map (sectionPull D ℂ) := by
  unfold sourceLinearSectionsMap
  simp only [Category.assoc]
  change _ = ((nativeGlobalSections R X.space).mapHomologicalComplex (.up ℤ)).map
      (godementCoefficient D σ) ≫ _
  rw [GodementCoefficientNormalization.direct_image (σ := σ) D]
  exact DirectImageCoefficientSections.square σ D.inclusion (localCoefficient D σ).hom

private abbrev U := ModuleCat.restrictScalars.{0,0,0} σ
private abbrev adj := ModuleCat.extendRestrictScalarsAdj σ

private theorem homology_mates
    {A B : CochainComplex (ModuleCat R) ℤ} {P Q : CochainComplex (ModuleCat ℂ) ℤ}
    (p : A ⟶ B) (q : P ⟶ Q)
    (u : B ⟶ ((U σ).mapHomologicalComplex (.up ℤ)).obj Q)
    (v : A ⟶ ((U σ).mapHomologicalComplex (.up ℤ)).obj P)
    (hcomp : p ≫ u = v ≫ ((U σ).mapHomologicalComplex (.up ℤ)).map q) (n : ℤ) :
    (ModuleCat.extendScalars σ).map (homologyMap p n) ≫
      ((adj σ).homEquiv _ _).symm (homologyMap u n ≫ (mappedCohomologyIso (U σ) Q n).hom) =
    ((adj σ).homEquiv _ _).symm (homologyMap v n ≫ (mappedCohomologyIso (U σ) P n).hom) ≫
       homologyMap q n := by
  let μ := (mappedCohomologyIso (U σ) Q n).hom
  let ν := (mappedCohomologyIso (U σ) P n).hom
  have h : homologyMap p n ≫ homologyMap u n =
      homologyMap v n ≫ homologyMap (((U σ).mapHomologicalComplex (.up ℤ)).map q) n := by
    simpa only [homologyMap_comp] using congrArg (fun t => homologyMap t n) hcomp
  have hs : homologyMap p n ≫ (homologyMap u n ≫ μ) =
      (homologyMap v n ≫ ν) ≫ (U σ).map (homologyMap q n) := by
    rw [← Category.assoc, h, Category.assoc, mappedCohomologyIso_naturality (U σ) q n,
      Category.assoc]
  exact (adj σ).homEquiv_naturality_right_square
    (homologyMap p n) (homologyMap u n ≫ μ) (homologyMap v n ≫ ν) (homologyMap q n) hs

theorem sections_mate_square (n : ℤ) :
    (ModuleCat.extendScalars σ).map (homologyMap (sectionPull D R) n) ≫
      sourceLinearSectionsMate (complement D) σ (localCoefficient D σ) n =
    sourceLinearSectionsMate X.space σ (globalCoefficient D σ) n ≫
      homologyMap (sectionPull D ℂ) n :=
  homology_mates σ (sectionPull D R) (sectionPull D ℂ)
    (sourceLinearSectionsMap (complement D) σ (localCoefficient D σ))
    (sourceLinearSectionsMap X.space σ (globalCoefficient D σ))
    (sections_square D σ) n

private theorem restricted_acyclic (hσ : σ.Flat) (T : TopCat) (E : ModuleSheaf ℂ T)
    (hE : NativeGlobalSectionsAcyclic ℂ T E) :
    NativeGlobalSectionsAcyclic R T ((restrict T σ).obj E) := by
  intro n
  exact ((ModuleCat.restrictScalars σ).map_isZero (hE n)).of_iso
    (RestrictionAcyclicity.objectIso T σ hσ E (n + 1))

private def comparisonToLocalGodement (A : Type) [CommRing A] (n : ℤ) :=
  nativeAcyclicHypercohomologyComputedIso A X.space (godementDirectImagePlus A D)
      (godementOpenDirectImageTerm_acyclic A D) n ≪≫
    (homologyFunctor (ModuleCat A) (.up ℤ) n).mapIso
      (globalPushforwardComplexIso A D.inclusion (godementConstantPlus A (complement D)).obj) ≪≫
    (nativeAcyclicHypercohomologyComputedIso A (complement D)
      (godementConstantPlus A (complement D))
      (godementConstantTerm_acyclic A (complement D)) n).symm

def mate (n : ℤ) :=
  sourceLinearSheafHypercohomologyMate X.space σ hσ (.direct (globalCoefficient D σ)) n

theorem godement_square (n : ℤ) :
    (ModuleCat.extendScalars σ).map (comparisonToLocalGodement D R n).hom ≫
      OrdinaryGodementCoefficientMate.mate (complement D) σ hσ n =
    mate D σ hσ n ≫ (comparisonToLocalGodement D ℂ n).hom := by
  let L := ModuleCat.extendScalars σ
  let O := complement D
  let cR := nativeAcyclicHypercohomologyComputedIso R X.space (godementDirectImagePlus R D)
    (godementOpenDirectImageTerm_acyclic R D) n
  let cS := nativeAcyclicHypercohomologyComputedIso ℂ X.space (godementDirectImagePlus ℂ D)
    (godementOpenDirectImageTerm_acyclic ℂ D) n
  let aR := nativeAcyclicHypercohomologyComputedIso R O (godementConstantPlus R O)
    (godementConstantTerm_acyclic R O) n
  let aS := nativeAcyclicHypercohomologyComputedIso ℂ O (godementConstantPlus ℂ O)
    (godementConstantTerm_acyclic ℂ O) n
  let p := homologyMap (sectionPull D R) n
  let q := homologyMap (sectionPull D ℂ) n
  let u := sourceLinearSectionsMate O σ (localCoefficient D σ) n
  let v := sourceLinearSectionsMate X.space σ (globalCoefficient D σ) n
  let m := OrdinaryGodementCoefficientMate.mate O σ hσ n
  have ha : L.map aR.hom ≫ u = m ≫ aS.hom :=
    sourceLinearSheafMate_acyclic_square O σ hσ (localCoefficient D σ)
      (godementConstantTerm_acyclic R O) (godementConstantTerm_acyclic ℂ O)
      (fun i => restricted_acyclic σ hσ O _ (godementConstantTerm_acyclic ℂ O i)) n
  have hc : L.map cR.hom ≫ v = mate D σ hσ n ≫ cS.hom :=
    sourceLinearSheafMate_acyclic_square X.space σ hσ (globalCoefficient D σ)
      (godementOpenDirectImageTerm_acyclic R D) (godementOpenDirectImageTerm_acyclic ℂ D)
      (fun i => restricted_acyclic σ hσ X.space _ (godementOpenDirectImageTerm_acyclic ℂ D i)) n
  have hp : L.map p ≫ u = v ≫ q := sections_mate_square D σ n
  apply (cancel_mono aS.hom).mp
  change (L.map (cR.hom ≫ p ≫ aR.inv) ≫ m) ≫ aS.hom =
    (mate D σ hσ n ≫ cS.hom ≫ q ≫ aS.inv) ≫ aS.hom
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← ha, ← Category.assoc (L.map aR.inv), ← L.map_comp, aR.inv_hom_id, L.map_id,
    Category.id_comp, hp, ← Category.assoc (L.map cR.hom), hc, Category.assoc]

theorem square (n : ℤ) :
    (ModuleCat.extendScalars σ).map (godementOpenCohomologyIso R D n).hom ≫
      ordinaryCoefficientComparison (complement D) σ hσ n =
    mate D σ hσ n ≫ (godementOpenCohomologyIso ℂ D n).hom := by
  let O := complement D
  let L := ModuleCat.extendScalars σ
  let eR := comparisonToLocalGodement D R n
  let eS := comparisonToLocalGodement D ℂ n
  let aR := ordinaryToGodementHyperIso R O n
  let aS := ordinaryToGodementHyperIso ℂ O n
  let t := ordinaryCoefficientComparison O σ hσ n
  have h := OrdinaryGodementCoefficientMate.augmentation_square O σ hσ n
  apply (cancel_mono aS.hom).mp
  change (L.map (eR.hom ≫ aR.inv) ≫ t) ≫ aS.hom =
      (mate D σ hσ n ≫ eS.hom ≫ aS.inv) ≫ aS.hom
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h, ← Category.assoc (L.map aR.inv), ← L.map_comp, aR.inv_hom_id, L.map_id,
    Category.id_comp]
  exact godement_square D σ hσ n

end CodexAIGC.GodementOpenCoefficientMate

#print axioms CodexAIGC.GodementOpenCoefficientMate.sections_square
#print axioms CodexAIGC.GodementOpenCoefficientMate.sections_mate_square
#print axioms CodexAIGC.GodementOpenCoefficientMate.godement_square
#print axioms CodexAIGC.GodementOpenCoefficientMate.square
