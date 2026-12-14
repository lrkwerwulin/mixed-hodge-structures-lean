import CodexAIGCFiberAcyclicResolution
import CodexAIGCFiberNeighborhoodAugmentation
import CodexAIGCFiberNeighborhoodGlobal

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
variable (y : T) (V : Opens T) (hy : y ∈ V)

/-- The restriction from the resolved neighborhood sections to the global
sections of the resolved fiber. -/
def fiberRestrictionGlobal :
    let U := preimageOpen f y V hy
    let I := nativePlusInjectiveComplex R S (constantPlus R S)
    letI := nativeGlobalSectionsZeroCh04 R (topologicalFiber f y)
    (((evaluationSheafFunctor R S U.val).mapHomologicalComplex (.up ℤ)).obj I) ⟶
    (((nativeGlobalSections R (topologicalFiber f y)).mapHomologicalComplex (.up ℤ)).obj
      (fiberConstantResolution R f y).obj) := by
  let U := preimageOpen f y V hy
  let W := TopCat.of U.val
  let Z := topologicalFiber f y
  let I := nativePlusInjectiveComplex R S (constantPlus R S)
  let p := toNeighborhood (fiber f y) U
  letI := nativeGlobalSectionsZeroCh04 R W
  letI := nativeGlobalSectionsZeroCh04 R Z
  exact (openGlobalComplexIso R U.val I).inv ≫
    ((nativeGlobalSections R W).mapHomologicalComplex (.up ℤ)).map
      (neighborhoodRestrictionComplex R (fiber f y) U I) ≫
    (globalPushforwardComplexIso R p (fiberConstantResolution R f y).obj).hom

/-- The ordinary pullback from the preimage of a neighborhood to its
fiber acts as the map on cohomology of resolved section restriction. -/
theorem ordinaryFiberPullback_acyclicModel [T2Space S]
    (hK : IsCompact (fiber f y)) (n : ℤ) :
    letI := fiberConstantAugmentation_quasiIso R f y
    ordinaryContinuousPullback R (fiberToOpenPreimage f y V hy) n ≫
      (ordinaryAcyclicModelIso R (fiberConstantResolution R f y)
        (fiberConstantAugmentation R f y) (fiberConstantResolution_acyclic R f y hK) n).hom =
    (ordinaryOpenInjectiveCohomologyIso R S (Opens.comap f.hom V) n).hom ≫
      homologyMap (fiberRestrictionGlobal R f y V hy) n := by
  let K := fiber f y
  let U := preimageOpen f y V hy
  let p := toNeighborhood K U
  let W := TopCat.of U.val
  let Z := topologicalFiber f y
  let I := nativePlusInjectiveComplex R S (constantPlus R S)
  let J := fiberConstantResolution R f y
  let b := fiberConstantAugmentation R f y
  let D := openInjectiveConstantPlus R S U.val
  let u := neighborhoodRestrictionComplex R K U I
  let a : constantPlus R W ⟶ D := ⟨openInjectiveConstantAugmentation R S U.val⟩
  letI := nativeGlobalSectionsZeroCh04 R W
  letI := nativeGlobalSectionsZeroCh04 R Z
  letI : D.obj.IsKInjective := openInjectiveConstant_isKInjective R S U.val
  letI : QuasiIso a.hom := openInjectiveConstantAugmentation_quasiIso R S U.val
  letI : QuasiIso b.hom := fiberConstantAugmentation_quasiIso R f y
  let G := (nativeGlobalSections R W).mapHomologicalComplex (.up ℤ)
  let e := openGlobalComplexIso R U.val I
  let eD := nativeHypercohomologyAnyReplacementIso R W (constantPlus R W) D.obj a.hom n
  let g := (globalPushforwardComplexIso R p J.obj).hom
  have hA : a.hom ≫ u =
      Classical.choose (exists_constantDirectImageComplex R p) ≫
        directImageComplexMap R p b.hom :=
    neighborhoodRestrictionComplex_augmentation R K U (injectiveAugmentation R S (constantPlus R S))
  have h := ordinaryPullback_acyclicModel R p D J a b
    (fiberConstantResolution_acyclic R f y hK) u hA n
  change ordinaryContinuousPullback R p n ≫
      (ordinaryAcyclicModelIso R J b (fiberConstantResolution_acyclic R f y hK) n).hom =
    (eD.hom ≫ homologyMap e.hom n) ≫ homologyMap (e.inv ≫ G.map u ≫ g) n
  rw [h]
  have he : homologyMap e.hom n ≫ homologyMap e.inv n = 𝟙 _ := by
    rw [← homologyMap_comp, e.hom_inv_id, homologyMap_id]
  simp only [homologyMap_comp, Category.assoc]
  rw [reassoc_of% he]

#print axioms ordinaryFiberPullback_acyclicModel

end CodexAIGC.ProperBaseChange
