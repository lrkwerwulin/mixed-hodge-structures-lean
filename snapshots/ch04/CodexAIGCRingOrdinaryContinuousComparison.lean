import CodexAIGCRingGlobalSheafificationQuasiIso
import CodexAIGCContinuousConstantSheafAugmentationQuasiIso
import CodexAIGCNativeObjectComplexDerivedGlobalSectionsIso
import CodexAIGCNativeAcyclicHypercohomologyComputation
import CodexAIGCNativeComplexFunctorExtendIso
import CodexAIGCPetersSteenbrinkCh04Foundations

/-! A selected comparison with the actual chapter ordinary-cohomology object.
Its map is built from the genuine constant-sheaf augmentation, the genuine
global sheafification unit, and the existing native acyclic computation.
The source is a candidate until its independent native receipt is passed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.MixedHodge.RingContinuousSingular
open NativeModuleSheaves
open ContinuousSingular
open PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M]

abbrev integerContinuousCochains : CochainComplex (ModuleCat.{0} R) ℤ :=
  (coefficientContinuousCochainComplex R (M := M)).extend ComplexShape.embeddingUpNat

def constantPlusIso :
    nativeSheafObjectAsBoundedComplex R (TopCat.of M)
        (PetersSteenbrink.Ch04.constantSheaf R (TopCat.of M)) ≅
      constantPlus R (TopCat.of M) :=
  ObjectProperty.isoMk _ (extendSingleIso ComplexShape.embeddingUpNat
    (PetersSteenbrink.Ch04.constantSheaf R (TopCat.of M)) 0 0 rfl)

def extendedConstantAugmentation :
    nativeSheafObjectAsBoundedComplex R (TopCat.of M)
        (PetersSteenbrink.Ch04.constantSheaf R (TopCat.of M)) ⟶
      nativeContinuousSingularSheafBoundedComplex R (M := M) :=
  ObjectProperty.homMk (extendMap (continuousConstantSheafAugmentation R M)
    ComplexShape.embeddingUpNat)

def ordinaryAugmentation : constantPlus R (TopCat.of M) ⟶
    nativeContinuousSingularSheafBoundedComplex R (M := M) :=
  (constantPlusIso R (M := M)).inv ≫ extendedConstantAugmentation R (M := M)

theorem ordinaryAugmentation_quasiIso (hLC : LocallyContractibleSpace M) :
    QuasiIso (ordinaryAugmentation R (M := M)).hom := by
  letI := continuousConstantSheafAugmentation_quasiIso R hLC
  change QuasiIso ((extendSingleIso ComplexShape.embeddingUpNat
    (PetersSteenbrink.Ch04.constantSheaf R (TopCat.of M)) 0 0 rfl).inv ≫
      extendMap (continuousConstantSheafAugmentation R M) ComplexShape.embeddingUpNat)
  infer_instance

def ordinaryDerivedIso (hLC : LocallyContractibleSpace M) :
    (CochainComplex.Plus.quasiIso (ModuleSheaf R (TopCat.of M))).Q.obj
        (constantPlus R (TopCat.of M)) ≅
      (CochainComplex.Plus.quasiIso (ModuleSheaf R (TopCat.of M))).Q.obj
        (nativeContinuousSingularSheafBoundedComplex R (M := M)) := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf R (TopCat.of M))
  letI : QuasiIso (ordinaryAugmentation R (M := M)).hom := ordinaryAugmentation_quasiIso R hLC
  letI : IsIso (W.Q.map (ordinaryAugmentation R (M := M))) :=
    W.Q_inverts _ (show W (ordinaryAugmentation R (M := M)) from by
      change QuasiIso (ordinaryAugmentation R (M := M)).hom
      infer_instance)
  exact asIso (W.Q.map (ordinaryAugmentation R (M := M)))

local instance : (nativeGlobalSections R (TopCat.of M)).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  letI : (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat.{0} R)).Additive := Functor.additive_of_preserves_binary_products _
  infer_instance

variable [MetrizableSpace M]

def sheafComputationIso (k : ℤ) :
    (nativeHypercohomologyFunctor R (TopCat.of M) k).obj
        ((CochainComplex.Plus.quasiIso (ModuleSheaf R (TopCat.of M))).Q.obj
          (nativeContinuousSingularSheafBoundedComplex R (M := M))) ≅
      ((nativeContinuousSingularSheafGlobalSectionsComplex R (M := M)).extend
        ComplexShape.embeddingUpNat).homology k :=
  nativeAcyclicHypercohomologyComputedIso R (TopCat.of M)
      (nativeContinuousSingularSheafBoundedComplex R (M := M))
      (nativeContinuousSingularSheafTerm_globalSectionsAcyclic R (M := M)) k ≪≫
    (homologyFunctor (ModuleCat.{0} R) (.up ℤ) k).mapIso
      (nativeFunctorMapComplexExtendIso (nativeGlobalSections R (TopCat.of M))
        (continuousCochainSheafComplex R M) ComplexShape.embeddingUpNat)

def ordinaryComputationIso (hLC : LocallyContractibleSpace M) (k : ℤ) :
    ordinaryCohomology R (TopCat.of M) k ≅
      ((nativeContinuousSingularSheafGlobalSectionsComplex R (M := M)).extend
        ComplexShape.embeddingUpNat).homology k :=
  (nativeHypercohomologyFunctor R (TopCat.of M) k).mapIso (ordinaryDerivedIso R hLC) ≪≫
    sheafComputationIso R (M := M) k

def extendedGlobalUnit : integerContinuousCochains R (M := M) ⟶
    (nativeContinuousSingularSheafGlobalSectionsComplex R (M := M)).extend
      ComplexShape.embeddingUpNat :=
  extendMap (nativeContinuousSingularGlobalSheafificationUnit R (M := M)) ComplexShape.embeddingUpNat

theorem extendedGlobalUnit_quasiIso : QuasiIso (extendedGlobalUnit R (M := M)) := by
  letI := nativeContinuousSingularGlobalSheafificationUnit_quasiIso R (M := M)
  change QuasiIso (extendMap (nativeContinuousSingularGlobalSheafificationUnit R (M := M))
    ComplexShape.embeddingUpNat)
  infer_instance

def globalUnitHomologyIso (k : ℤ) :
    (integerContinuousCochains R (M := M)).homology k ≅
      ((nativeContinuousSingularSheafGlobalSectionsComplex R (M := M)).extend
        ComplexShape.embeddingUpNat).homology k := by
  letI := extendedGlobalUnit_quasiIso R (M := M)
  exact asIso (homologyMap (extendedGlobalUnit R (M := M)) k)

/-- Direction fixed for subsequent actual coefficient and pullback squares. -/
def rawCohomologyIsoOrdinary (hLC : LocallyContractibleSpace M) (k : ℤ) :
    (integerContinuousCochains R (M := M)).homology k ≅ ordinaryCohomology R (TopCat.of M) k :=
  globalUnitHomologyIso R (M := M) k ≪≫ (ordinaryComputationIso R hLC k).symm

/-- The selected comparison is normalized by the actual sheafification cochain map. -/
theorem rawCohomologyIsoOrdinary_unit_normalization (hLC : LocallyContractibleSpace M) (k : ℤ) :
    (rawCohomologyIsoOrdinary R hLC k).hom ≫ (ordinaryComputationIso R hLC k).hom =
      homologyMap (extendedGlobalUnit R (M := M)) k := by
  simp only [rawCohomologyIsoOrdinary, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The same selected comparison on the actual nonnegative raw cochain carrier. -/
def continuousCohomologyIsoOrdinary (hLC : LocallyContractibleSpace M) (n : ℕ) :
    (coefficientContinuousCochainComplex R (M := M)).homology n ≅
      ordinaryCohomology R (TopCat.of M) (n : ℤ) :=
  ((coefficientContinuousCochainComplex R (M := M)).extendHomologyIso
    ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl)).symm ≪≫
    rawCohomologyIsoOrdinary R hLC (n : ℤ)

theorem continuousCohomologyIsoOrdinary_unit_normalization
    (hLC : LocallyContractibleSpace M) (n : ℕ) :
    (continuousCohomologyIsoOrdinary R hLC n).hom ≫
        (ordinaryComputationIso R hLC (n : ℤ)).hom =
      ((coefficientContinuousCochainComplex R (M := M)).extendHomologyIso
        ComplexShape.embeddingUpNat
          (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl)).inv ≫
        homologyMap (extendedGlobalUnit R (M := M)) (n : ℤ) := by
  dsimp only [continuousCohomologyIsoOrdinary, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, rawCohomologyIsoOrdinary_unit_normalization]

end CodexAIGC.MixedHodge.RingContinuousSingular

#check CodexAIGC.MixedHodge.RingContinuousSingular.rawCohomologyIsoOrdinary
#check CodexAIGC.MixedHodge.RingContinuousSingular.continuousCohomologyIsoOrdinary
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.ordinaryAugmentation_quasiIso
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.ordinaryDerivedIso
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.sheafComputationIso
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.extendedGlobalUnit_quasiIso
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.rawCohomologyIsoOrdinary
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.rawCohomologyIsoOrdinary_unit_normalization
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousCohomologyIsoOrdinary
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousCohomologyIsoOrdinary_unit_normalization
