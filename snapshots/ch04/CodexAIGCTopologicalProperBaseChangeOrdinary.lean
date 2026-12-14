import CodexAIGCFiberOrdinaryModelComparison

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

/-- For a closed map with compact fiber in a Hausdorff source, the original
stalk comparison arrow is the proper base change isomorphism. -/
theorem ordinaryDerivedFiberIso_hom_eq_stalkFiberComparison
    (R : Type) [CommRing R] {S T : TopCat} [T2Space S] (f : S ⟶ T)
    (y : T) (hf : IsClosedMap f) (hK : IsCompact (fiber f y)) (n : ℤ) :
    (ordinaryDerivedFiberIso R f y hf hK n).hom = stalkFiberComparison R f y n := by
  let e := ordinaryDerivedFiberIso R f y hf hK n
  letI := fiberConstantAugmentation_quasiIso R f y
  let a := ordinaryAcyclicModelIso R (fiberConstantResolution R f y)
    (fiberConstantAugmentation R f y) (fiberConstantResolution_acyclic R f y hK) n
  let I := nativePlusInjectiveComplex R S (constantPlus R S)
  let D := (derivedDirectImagePlus R f (constantPlus R S)).obj
  let G := CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R T y
  let C := (G.mapHomologicalComplex (.up ℤ)).mapIso (DirectImageCochainFunctor.nativeIso R f I)
  let B := fiberSectionsComplexIso R f y hf hK I
  let E := fiberGlobalSectionsIso R f y
  let M := mappedCohomologyIso G D n
  let c := G.map (canonicalDirectImageCohomologyIso R f n).hom
  apply (Classical.choose_spec (exists_stalkFiberComparison R f y n)).2
  intro V hy z
  let u := (localDirectImageCohomologyUnit R f n).app (op V) ≫
    TopCat.Presheaf.germ (localDirectImageCohomologySheaf R f n).obj V y hy
  let o := ordinaryOpenInjectiveCohomologyIso R S (Opens.comap f.hom V) n
  let N := evaluateDirectImageComplexIso R f V
  let g := evaluationGermComplex R V y hy D
  let p := ordinaryContinuousPullback R (fiberToOpenPreimage f y V hy) n
  have he : e.hom ≫ a.hom =
      c ≫ M.inv ≫ homologyMap C.hom n ≫ homologyMap B.hom n ≫ homologyMap E.inv n :=
    ordinaryDerivedFiberIso_comp_acyclicModel R f y hf hK n
  have hg₀ : u ≫ c = (o.hom ≫ homologyMap N.inv n) ≫ homologyMap g n ≫ M.hom :=
    localDirectImageGerm_comp_canonicalComparison R f y V hy n
  have hg : u ≫ c ≫ M.inv = o.hom ≫ homologyMap N.inv n ≫ homologyMap g n := by
    have h := congrArg (fun m => m ≫ M.inv) hg₀
    have h' : u ≫ c ≫ M.inv =
        (o.hom ≫ homologyMap N.inv n ≫ homologyMap g n) ≫ 𝟙 _ := by
      simpa only [Category.assoc, M.hom_inv_id] using h
    exact h'.trans (Category.comp_id _)
  have hr : N.inv ≫ g ≫ C.hom ≫ B.hom ≫ E.inv = fiberRestrictionGlobal R f y V hy :=
    fiberRestrictionGlobal_eq_germ R f y hf hK V hy
  have hp : p ≫ a.hom = o.hom ≫ homologyMap (fiberRestrictionGlobal R f y V hy) n :=
    ordinaryFiberPullback_acyclicModel R f y V hy hK n
  have h : u ≫ e.hom = p := by
    apply (cancel_mono a.hom).mp
    calc
      (u ≫ e.hom) ≫ a.hom = (u ≫ c ≫ M.inv) ≫
          homologyMap C.hom n ≫ homologyMap B.hom n ≫ homologyMap E.inv n := by
        simp only [Category.assoc, he]
      _ = o.hom ≫ homologyMap (N.inv ≫ g ≫ C.hom ≫ B.hom ≫ E.inv) n := by
        rw [hg]
        simp only [homologyMap_comp, Category.assoc]
      _ = p ≫ a.hom := by rw [hr, hp]
  exact ConcreteCategory.congr_hom h z

theorem stalkFiberComparison_isIso_of_closed_compact
    (R : Type) [CommRing R] {S T : TopCat} [T2Space S] (f : S ⟶ T)
    (y : T) (hf : IsClosedMap f) (hK : IsCompact (fiber f y)) (n : ℤ) :
    IsIso (stalkFiberComparison R f y n) := by
  rw [← ordinaryDerivedFiberIso_hom_eq_stalkFiberComparison R f y hf hK n]
  infer_instance

#print axioms ordinaryDerivedFiberIso_hom_eq_stalkFiberComparison
#print axioms stalkFiberComparison_isIso_of_closed_compact

end CodexAIGC.ProperBaseChange
