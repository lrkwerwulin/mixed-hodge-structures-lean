import CodexAIGCProperFiberComplex
import CodexAIGCSoftModuleAcyclic
import CodexAIGCNativeAcyclicHypercohomologyComputation
import CodexAIGCInverseImageHomology
import CodexAIGCDirectImageCochainFunctor
import CodexAIGCSheafFilteredQuasiIsoDetection

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

variable {X Y : TopCat.{0}} (R : Type) [CommRing R]

/-- Inverse image to the fiber, retaining the lower bound of the original complex. -/
def fiberPullbackPlus (f : X ⟶ Y) (y : Y) (C : CochainComplex.Plus (ModuleSheaf R X)) :
    CochainComplex.Plus (ModuleSheaf R (TopCat.of (fiber f y))) :=
  ⟨inverseImageComplex R (subsetInclusion (fiber f y)) C.obj, by
    obtain ⟨n, hn⟩ := C.property
    letI := hn
    let F := TopCat.Sheaf.pullback (ModuleCat R) (subsetInclusion (fiber f y))
    letI : F.IsLeftAdjoint :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) _).isLeftAdjoint
    refine ⟨n, (CochainComplex.isStrictlyGE_iff _ _).2 ?_⟩
    intro i hi
    exact F.map_isZero (C.obj.isZero_of_isStrictlyGE n i hi)⟩

private theorem globalSectionsPreservesZero (Z : TopCat.{0}) :
    (nativeGlobalSections R Z).PreservesZeroMorphisms := by
  dsimp only [nativeGlobalSections]
  infer_instance

private def fiberSectionsGlobalComplexIso (f : X ⟶ Y) (y : Y)
    (C : CochainComplex.Plus (ModuleSheaf R X)) :
    letI := globalSectionsPreservesZero R (TopCat.of (fiber f y))
    (((nativeGlobalSections R (TopCat.of (fiber f y))).mapHomologicalComplex (.up ℤ)).obj
      (fiberPullbackPlus R f y C).obj) ≅
      (((sectionsOnFiber R f y).mapHomologicalComplex (.up ℤ)).obj C.obj) := by
  letI := globalSectionsPreservesZero R (TopCat.of (fiber f y))
  let j := subsetInclusion (fiber f y)
  let F := TopCat.Sheaf.pullback (ModuleCat R) j
  let e := NativeSheafCoefficients.globalSectionsWholeIso (TopCat.of (fiber f y)) R
  refine Hom.isoOfComponents (fun n => e.app (F.obj (C.obj.X n))) ?_
  intro n m h
  have h' : n+1=m := h
  subst m
  simp only [Functor.mapHomologicalComplex_obj_d, fiberPullbackPlus, inverseImageComplex,
    CochainComplex.of_d]
  exact (e.hom.naturality (F.map (C.obj.d n (n+1)))).symm

private def stalkDirectImageComplexIso (f : X ⟶ Y) (y : Y)
    (I : CochainComplex (ModuleSheaf R X) ℤ) :
    ((SheafFilteredQuasiIsoDetection.onComplexes R Y y).obj (directImageComplex R f I)) ≅
      (((stalkOfDirectImage R f y).mapHomologicalComplex (.up ℤ)).obj I) :=
  (SheafFilteredQuasiIsoDetection.onComplexes R Y y).mapIso
    (DirectImageCochainFunctor.nativeIso R f I)

/-- Proper base change on cohomology for the native derived direct image and
the bounded-below inverse image complex on the topological fiber. -/
def stalkDerivedDirectImageFiberIso [T2Space X] (f : X ⟶ Y) (y : Y)
    (hf : IsClosedMap f) (hK : IsCompact (fiber f y))
    (C : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    (SheafFilteredQuasiIsoDetection.stalk R Y y).obj
      ((derivedDirectImagePlus R f C).obj.homology n) ≅
      hypercohomology R (TopCat.of (fiber f y)) (fiberPullbackPlus R f y C) n := by
  let Z := TopCat.of (fiber f y)
  let j := subsetInclusion (fiber f y)
  let I := nativePlusInjectiveComplex R X C
  let N := nativePlusLowerBound R X C - 1
  let Iplus : CochainComplex.Plus (ModuleSheaf R X) := ⟨I, ⟨N, inferInstance⟩⟩
  let J := fiberPullbackPlus R f y Iplus
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hK
  let a := injectiveAugmentation R X C
  let b : fiberPullbackPlus R f y C ⟶ J := ⟨inverseImageComplexMap R j a⟩
  letI : QuasiIso a := by
    change QuasiIso
      (nativeComplexInjectiveReplacementι R X C.obj (nativePlusLowerBound R X C))
    infer_instance
  have hb : QuasiIso b.hom := InverseImageHomology.map_quasiIso R j a
  have hJ (i : ℤ) : NativeGlobalSectionsAcyclic R Z (J.obj.X i) := by
    letI : Injective (I.X i) := nativeComplexInjectiveReplacement_degree_injective
      R X C.obj (nativePlusLowerBound R X C) i
    exact nativeGlobalSectionsAcyclic_of_isSoft _
      (isSoft_restriction_of_injective (I.X i) (fiber f y) hK)
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf R Z)
  letI : IsIso (W.Q.map b) := Localization.inverts W.Q W b hb
  let H := homologyFunctor (ModuleCat R) (.up ℤ) n
  exact (mappedCohomologyIso (SheafFilteredQuasiIsoDetection.stalk R Y y)
      (derivedDirectImagePlus R f C).obj n).symm ≪≫
    H.mapIso (stalkDirectImageComplexIso R f y I) ≪≫
    H.mapIso (fiberSectionsComplexIso R f y hf hK I) ≪≫
    (H.mapIso (fiberSectionsGlobalComplexIso R f y Iplus)).symm ≪≫
    (nativeAcyclicHypercohomologyComputedIso R Z J hJ n).symm ≪≫
    ((nativeHypercohomologyFunctor R Z n).mapIso (asIso (W.Q.map b))).symm

#print axioms stalkDerivedDirectImageFiberIso

end CodexAIGC.ProperBaseChange
