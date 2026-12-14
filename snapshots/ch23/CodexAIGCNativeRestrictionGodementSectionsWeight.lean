import CodexAIGCNativeRestrictionGodementSections
import CodexAIGCSubobjectNaturalIsoTransport
import CodexAIGCSubobjectFunctorComposition
import CodexAIGCNativeSheafFilteredComplexData

/-! Actual: the actual selected W steps commute with
restriction and signed Godement global sections. Global sections are only
used as a mono-preserving right adjoint, not as an exact functor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory NativeModuleSheaves NativeGodement NativeSheafFilteredComplexData
open ExactFunctorFiltrations
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

local instance godementWeightTotalPreservesMonos {A : Type} [CommRing A] :
    (totalResolutionFunctor A X).PreservesMonomorphisms :=
  CategoryTheory.Functor.preservesMonomorphisms_of_map_exact _
    (((totalResolutionFunctor A X).exact_tfae.out 2 1).mp
      (inferInstance : (totalResolutionFunctor A X).PreservesHomology))

local instance godementWeightSectionsPreservesMonos {A : Type} [CommRing A] :
    ((nativeGlobalSections A X).mapHomologicalComplex (.up ℤ)).PreservesMonomorphisms := by
  letI : (nativeGlobalSections A X).PreservesMonomorphisms := inferInstance
  infer_instance

local instance godementWeightRestrictionPreservesMonos :
    ((restrict X f).mapHomologicalComplex (.up ℤ)).PreservesMonomorphisms :=
  CategoryTheory.Functor.preservesMonomorphisms_of_map_exact _
    ((((restrict X f).mapHomologicalComplex (.up ℤ)).exact_tfae.out 2 1).mp
      (inferInstance : ((restrict X f).mapHomologicalComplex (.up ℤ)).PreservesHomology))

local instance godementWeightModuleRestrictionPreservesMonos :
    ((ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ)).PreservesMonomorphisms := by
  infer_instance

instance restrictedGodementSections_preservesMonomorphisms :
    (restrictedGodementSectionsFunctor X f).PreservesMonomorphisms := by
  letI : (totalResolutionFunctor S X).PreservesMonomorphisms :=
    godementWeightTotalPreservesMonos X
  letI : ((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).PreservesMonomorphisms :=
    godementWeightSectionsPreservesMonos X
  letI : ((ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ)).PreservesMonomorphisms :=
    godementWeightModuleRestrictionPreservesMonos f
  unfold restrictedGodementSectionsFunctor
  infer_instance

instance godementRestrictedSections_preservesMonomorphisms :
    (godementRestrictedSectionsFunctor X f).PreservesMonomorphisms := by
  letI : ((restrict X f).mapHomologicalComplex (.up ℤ)).PreservesMonomorphisms :=
    godementWeightRestrictionPreservesMonos X f
  letI : (totalResolutionFunctor R X).PreservesMonomorphisms :=
    godementWeightTotalPreservesMonos X
  letI : ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).PreservesMonomorphisms :=
    godementWeightSectionsPreservesMonos X
  unfold godementRestrictedSectionsFunctor
  infer_instance

def restrictedGodementSectionsWeightStep (C : BoundedFiltered S X) (a : ℤ) :
    Subobject ((restrictedGodementSectionsFunctor X f).obj C.complex) :=
  mappedSubobject (restrictedGodementSectionsFunctor X f) (C.weight.step a)

def godementRestrictedSectionsWeightStep (C : BoundedFiltered S X) (a : ℤ) :
    Subobject ((godementRestrictedSectionsFunctor X f).obj C.complex) :=
  mappedSubobject (godementRestrictedSectionsFunctor X f) (C.weight.step a)

lemma restrictGodementSections_weight_step
    (C : BoundedFiltered S X) (a : ℤ) :
    (Subobject.map ((restrictGodementSectionsNatIso X f).app C.complex).hom).obj
      (restrictedGodementSectionsWeightStep X f C a) =
        godementRestrictedSectionsWeightStep X f C a :=
  mappedSubobject_naturalIso_transport (restrictGodementSectionsNatIso X f)
    (C.weight.step a)

lemma restrictGodementSections_weight_arrow
    (C : BoundedFiltered S X) (a : ℤ) :
    (restrictedGodementSectionsFunctor X f).map (C.weight.step a).arrow ≫
        (restrictGodementSectionsNatIso X f).hom.app C.complex =
      (restrictGodementSectionsNatIso X f).hom.app
          (C.weight.step a : CochainComplex (ModuleSheaf S X) ℤ) ≫
        (godementRestrictedSectionsFunctor X f).map (C.weight.step a).arrow :=
  restrictGodementSectionsNatIso_naturality X f (C.weight.step a).arrow

lemma restrictedGodementSectionsWeightStep_nested
    (C : BoundedFiltered S X) (a : ℤ) :
    restrictedGodementSectionsWeightStep X f C a =
      mappedSubobject ((ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ))
        (mappedSubobject ((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ))
          (mappedSubobject (totalResolutionFunctor S X) (C.weight.step a))) := by
  rw [mappedSubobject_comp, mappedSubobject_comp]
  rfl

lemma godementRestrictedSectionsWeightStep_nested
    (C : BoundedFiltered S X) (a : ℤ) :
    godementRestrictedSectionsWeightStep X f C a =
      mappedSubobject ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ))
        (mappedSubobject (totalResolutionFunctor R X)
          (mappedSubobject ((restrict X f).mapHomologicalComplex (.up ℤ))
            (C.weight.step a))) := by
  rw [mappedSubobject_comp, mappedSubobject_comp]
  rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients
