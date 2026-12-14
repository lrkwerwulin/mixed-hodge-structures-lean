import CodexAIGCProperFiberOrdinary
import CodexAIGCOrdinaryPullbackAcyclicModel

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) (y : T)

/-- The inverse image of the ambient constant injective resolution, viewed on
the actual topological fiber. -/
def fiberConstantResolution : CochainComplex.Plus (ModuleSheaf R (topologicalFiber f y)) :=
  let C := constantPlus R S
  let I := nativePlusInjectiveComplex R S C
  let b := nativePlusLowerBound R S C - 1
  let Iplus : CochainComplex.Plus (ModuleSheaf R S) := ⟨I, ⟨b, inferInstance⟩⟩
  fiberPullbackPlus R f y Iplus

def fiberConstantAugmentation :
    constantPlus R (topologicalFiber f y) ⟶ fiberConstantResolution R f y :=
  ⟨constantPullbackUnitComplex R (fiberInclusion f y) ≫
    inverseImageComplexMap R (fiberInclusion f y)
      (injectiveAugmentation R S (constantPlus R S))⟩

theorem fiberConstantAugmentation_quasiIso : QuasiIso (fiberConstantAugmentation R f y).hom := by
  let a := injectiveAugmentation R S (constantPlus R S)
  let j := fiberInclusion f y
  letI : QuasiIso a := by
    change QuasiIso (nativeComplexInjectiveReplacementι R S (constantPlus R S).obj
      (nativePlusLowerBound R S (constantPlus R S)))
    infer_instance
  letI : QuasiIso (inverseImageComplexMap R j a) := InverseImageHomology.map_quasiIso R j a
  letI : IsIso (constantPullbackUnitComplex R j) := constantPullbackUnitComplex_isIso R j
  change QuasiIso (constantPullbackUnitComplex R j ≫ inverseImageComplexMap R j a)
  infer_instance

theorem fiberConstantResolution_acyclic [T2Space S] (hK : IsCompact (fiber f y)) (i : ℤ) :
    NativeGlobalSectionsAcyclic R (topologicalFiber f y) ((fiberConstantResolution R f y).obj.X i) := by
  let Z := topologicalFiber f y
  let I := nativePlusInjectiveComplex R S (constantPlus R S)
  letI : T2Space Z := by
    change T2Space (fiber f y)
    infer_instance
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hK
  letI : Injective (I.X i) := nativeComplexInjectiveReplacement_degree_injective
    R S (constantPlus R S).obj (nativePlusLowerBound R S (constantPlus R S)) i
  exact nativeGlobalSectionsAcyclic_of_isSoft _
    (isSoft_restriction_of_injective (I.X i) (fiber f y) hK)

#print axioms fiberConstantAugmentation_quasiIso
#print axioms fiberConstantResolution_acyclic

end CodexAIGC.ProperBaseChange
