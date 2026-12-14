import CodexAIGCProperFiberDerived
import CodexAIGCPetersSteenbrinkCh04CanonicalDirectImage

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

variable {X Y : TopCat.{0}} (R : Type) [CommRing R]

/-- The normalized comparison of the constant complex with its inverse image
is an isomorphism for every continuous map. -/
theorem constantPullbackUnitComplex_isIso (f : X ⟶ Y) :
    IsIso (constantPullbackUnitComplex R f) := by
  let F := TopCat.Sheaf.pullback (ModuleCat R) f
  letI : F.IsLeftAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isLeftAdjoint
  let u := constantPullbackUnitComplex R f
  haveI (i : ℤ) : IsIso (u.f i) := by
    by_cases hi : i = 0
    · subst i
      have h := (Classical.choose_spec (exists_constantPullbackUnitComplex R f)).1
      change u.f 0 = _ at h
      rw [h]
      infer_instance
    · have hX := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
        (constantSheaf R X) i hi
      have hY := F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
        (constantSheaf R Y) i hi)
      exact isIso_of_source_target_iso_zero (u.f i) hX.isoZero hY.isoZero
  exact HomologicalComplex.Hom.isIso_of_components u

/-- An isomorphism between the actual stalk of the sheafified local
cohomology and the ordinary cohomology of the topological fiber. -/
def ordinaryDerivedFiberIso [T2Space X] (f : X ⟶ Y) (y : Y) (hf : IsClosedMap f)
    (hK : IsCompact (fiber f y)) (n : ℤ) :
    moduleSheafStalk R (localDirectImageCohomologySheaf R f n) y ≅
      ordinaryCohomology R (topologicalFiber f y) n := by
  let Z := topologicalFiber f y
  let j := fiberInclusion f y
  let C := constantPlus R X
  let K := fiberPullbackPlus R f y C
  let a : constantPlus R Z ⟶ K := ⟨constantPullbackUnitComplex R j⟩
  letI : IsIso a.hom := constantPullbackUnitComplex_isIso R j
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf R Z)
  letI : IsIso (W.Q.map a) := Localization.inverts W.Q W a
    (show QuasiIso a.hom from inferInstance)
  exact (CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R Y y).mapIso
      (canonicalDirectImageCohomologyIso R f n) ≪≫
    stalkDerivedDirectImageFiberIso R f y hf hK C n ≪≫
    ((nativeHypercohomologyFunctor R Z n).mapIso (asIso (W.Q.map a))).symm

#print axioms constantPullbackUnitComplex_isIso
#print axioms ordinaryDerivedFiberIso

end CodexAIGC.ProperBaseChange
