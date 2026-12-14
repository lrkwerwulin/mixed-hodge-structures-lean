import CodexAIGCFiberRestrictionGermEquality

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

variable (R : Type) [CommRing R] {S T : TopCat} [T2Space S] (f : S ⟶ T) (y : T)
variable (hf : IsClosedMap f) (hK : IsCompact (fiber f y)) (n : ℤ)

/-- Compare the derived fiber isomorphism with the cohomology of the acyclic
fiber resolution. Its arrow is assembled from the degreewise stalk map. -/
theorem ordinaryDerivedFiberIso_comp_acyclicModel :
    let I := nativePlusInjectiveComplex R S (constantPlus R S)
    let D := (derivedDirectImagePlus R f (constantPlus R S)).obj
    let G := CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R T y
    letI := fiberConstantAugmentation_quasiIso R f y
    (ordinaryDerivedFiberIso R f y hf hK n).hom ≫
      (ordinaryAcyclicModelIso R (fiberConstantResolution R f y)
        (fiberConstantAugmentation R f y) (fiberConstantResolution_acyclic R f y hK) n).hom =
    G.map (canonicalDirectImageCohomologyIso R f n).hom ≫ (mappedCohomologyIso G D n).inv ≫
      homologyMap ((G.mapHomologicalComplex (.up ℤ)).mapIso
        (DirectImageCochainFunctor.nativeIso R f I)).hom n ≫
      homologyMap (fiberSectionsComplexIso R f y hf hK I).hom n ≫
      homologyMap (fiberGlobalSectionsIso R f y).inv n := by
  let C := constantPlus R S
  let I := nativePlusInjectiveComplex R S C
  let Z := topologicalFiber f y
  let j := fiberInclusion f y
  let K := fiberPullbackPlus R f y C
  let J := fiberConstantResolution R f y
  let u : constantPlus R Z ⟶ K := ⟨constantPullbackUnitComplex R j⟩
  let v : K ⟶ J := ⟨inverseImageComplexMap R j (injectiveAugmentation R S C)⟩
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf R Z)
  let L := nativeHypercohomologyFunctor R Z n
  letI : IsIso u.hom := constantPullbackUnitComplex_isIso R j
  letI : QuasiIso (injectiveAugmentation R S C) := by
    change QuasiIso (nativeComplexInjectiveReplacementι R S C.obj (nativePlusLowerBound R S C))
    infer_instance
  have hvQ : QuasiIso v.hom := InverseImageHomology.map_quasiIso R j (injectiveAugmentation R S C)
  letI : IsIso (W.Q.map v) := Localization.inverts W.Q W v hvQ
  letI : IsIso (W.Q.map u) := Localization.inverts W.Q W u (show QuasiIso u.hom by infer_instance)
  letI := fiberConstantAugmentation_quasiIso R f y
  let e := nativeAcyclicHypercohomologyComputedIso R Z J
    (fiberConstantResolution_acyclic R f y hK) n
  let D := (derivedDirectImagePlus R f C).obj
  let G := CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R T y
  let m := G.map (canonicalDirectImageCohomologyIso R f n).hom ≫ (mappedCohomologyIso G D n).inv ≫
      homologyMap ((G.mapHomologicalComplex (.up ℤ)).mapIso
        (DirectImageCochainFunctor.nativeIso R f I)).hom n ≫
      homologyMap (fiberSectionsComplexIso R f y hf hK I).hom n ≫
      homologyMap (fiberGlobalSectionsIso R f y).inv n
  change (m ≫ e.inv ≫ L.map (inv (W.Q.map v)) ≫ L.map (inv (W.Q.map u))) ≫
    (L.map (W.Q.map (fiberConstantAugmentation R f y)) ≫ e.hom) = m
  have haug : fiberConstantAugmentation R f y = u ≫ v := rfl
  rw [haug, W.Q.map_comp, L.map_comp]
  simp only [Category.assoc]
  have hu : L.map (inv (W.Q.map u)) ≫ L.map (W.Q.map u) = 𝟙 _ := by
    rw [← L.map_comp, IsIso.inv_hom_id, L.map_id]
  have hv : L.map (inv (W.Q.map v)) ≫ L.map (W.Q.map v) = 𝟙 _ := by
    rw [← L.map_comp, IsIso.inv_hom_id, L.map_id]
  simp only [reassoc_of% hu, reassoc_of% hv, e.inv_hom_id]
  exact Category.comp_id m

#print axioms ordinaryDerivedFiberIso_comp_acyclicModel

end CodexAIGC.ProperBaseChange
