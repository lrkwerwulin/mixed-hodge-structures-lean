import CodexAIGCLocalDirectImageFiberGerm
import CodexAIGCOrdinaryFiberPullbackModel

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.NativeSheafCoefficients
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) (y : T)

def fiberGlobalSectionsIso :
    let I := nativePlusInjectiveComplex R S (constantPlus R S)
    letI := nativeGlobalSectionsZeroCh04 R (topologicalFiber f y)
    (((nativeGlobalSections R (topologicalFiber f y)).mapHomologicalComplex (.up ℤ)).obj
      (fiberConstantResolution R f y).obj) ≅
      (((sectionsOnFiber R f y).mapHomologicalComplex (.up ℤ)).obj I) := by
  let Z := topologicalFiber f y
  let j := fiberInclusion f y
  let F := TopCat.Sheaf.pullback (ModuleCat R) j
  let I := nativePlusInjectiveComplex R S (constantPlus R S)
  let e := globalSectionsWholeIso Z R
  letI := nativeGlobalSectionsZeroCh04 R Z
  refine Hom.isoOfComponents (fun n => e.app (F.obj (I.X n))) ?_
  intro i k hik
  have h : i+1=k := hik
  subst k
  simp only [Functor.mapHomologicalComplex_obj_d, fiberConstantResolution, fiberPullbackPlus,
    inverseImageComplex, CochainComplex.of_d]
  exact (e.hom.naturality (F.map (I.d i (i+1)))).symm

/-- The restriction computed through the stalk agrees on cochains with direct
restriction from any neighborhood of the fiber. -/
theorem fiberRestrictionGlobal_eq_germ [T2Space S] (hf : IsClosedMap f)
    (hK : IsCompact (fiber f y)) (V : Opens T) (hy : y ∈ V) :
    let I := nativePlusInjectiveComplex R S (constantPlus R S)
    let G := CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R T y
    (evaluateDirectImageComplexIso R f V).inv ≫
      evaluationGermComplex R V y hy (derivedDirectImagePlus R f (constantPlus R S)).obj ≫
      ((G.mapHomologicalComplex (.up ℤ)).mapIso (DirectImageCochainFunctor.nativeIso R f I)).hom ≫
      (fiberSectionsComplexIso R f y hf hK I).hom ≫ (fiberGlobalSectionsIso R f y).inv =
        fiberRestrictionGlobal R f y V hy := by
  let I := nativePlusInjectiveComplex R S (constantPlus R S)
  let G := CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R T y
  let U := preimageOpen f y V hy
  let W := TopCat.of U.val
  let Z := topologicalFiber f y
  let E := fiberGlobalSectionsIso R f y
  let A := evaluateDirectImageComplexIso R f V
  let B := evaluationGermComplex R V y hy (derivedDirectImagePlus R f (constantPlus R S)).obj
  let C := (G.mapHomologicalComplex (.up ℤ)).mapIso (DirectImageCochainFunctor.nativeIso R f I)
  let D := fiberSectionsComplexIso R f y hf hK I
  let u := neighborhoodRestrictionComplex R (fiber f y) U I
  let e := openGlobalComplexIso R U.val I
  let g := globalPushforwardComplexIso R (toNeighborhood (fiber f y) U)
    (fiberConstantResolution R f y).obj
  letI := nativeGlobalSectionsZeroCh04 R W
  letI := nativeGlobalSectionsZeroCh04 R Z
  let F := (nativeGlobalSections R W).mapHomologicalComplex (.up ℤ)
  change A.inv ≫ B ≫ C.hom ≫ D.hom ≫ E.inv = fiberRestrictionGlobal R f y V hy
  apply (cancel_mono E.hom).mp
  have ht : (A.inv ≫ B ≫ C.hom ≫ D.hom ≫ E.inv) ≫ E.hom = A.inv ≫ B ≫ C.hom ≫ D.hom := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [ht]
  apply HomologicalComplex.hom_ext
  intro i
  rw [directImageFiberGerm_f R f y hf hK V hy i]
  have h := neighborhoodRestrictionGlobal_f R (fiber f y) U I i
  change (F.map u ≫ g.hom).f i ≫ E.hom.f i =
    e.hom.f i ≫ restrictNeighborhoodSection (I.X i) (fiber f y) U at h
  change restrictNeighborhoodSection (I.X i) (fiber f y) U =
    ((e.inv ≫ F.map u ≫ g.hom) ≫ E.hom).f i
  have he : e.inv.f i ≫ e.hom.f i = 𝟙 _ :=
    congrArg (fun m => HomologicalComplex.Hom.f m i) e.inv_hom_id
  simp only [HomologicalComplex.comp_f, Category.assoc] at h ⊢
  rw [h, ← Category.assoc, he]
  exact (Category.id_comp _).symm

#print axioms fiberRestrictionGlobal_eq_germ

end CodexAIGC.ProperBaseChange
