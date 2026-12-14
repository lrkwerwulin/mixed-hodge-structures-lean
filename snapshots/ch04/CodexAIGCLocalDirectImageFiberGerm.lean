import CodexAIGCLocalDirectImageGermComparison

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

/-- After identifying the direct-image complex with the termwise pushforward,
a germ of the resolved sections restricts to the same fiber section as the
original neighborhood restriction. -/
theorem directImageFiberGerm_f
    (R : Type) [CommRing R] {S T : TopCat} [T2Space S] (f : S ⟶ T)
    (y : T) (hf : IsClosedMap f) (hK : IsCompact (fiber f y))
    (V : Opens T) (hy : y ∈ V) (i : ℤ) :
    let I := nativePlusInjectiveComplex R S (constantPlus R S)
    let G := CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R T y
    ((evaluateDirectImageComplexIso R f V).inv ≫
      evaluationGermComplex R V y hy (derivedDirectImagePlus R f (constantPlus R S)).obj ≫
      ((G.mapHomologicalComplex (.up ℤ)).mapIso (DirectImageCochainFunctor.nativeIso R f I)).hom ≫
      (fiberSectionsComplexIso R f y hf hK I).hom).f i =
        restrictNeighborhoodSection (I.X i) (fiber f y) (preimageOpen f y V hy) := by
  let I := nativePlusInjectiveComplex R S (constantPlus R S)
  let G := CodexAIGC.SheafFilteredQuasiIsoDetection.stalk R T y
  let A := (TopCat.Sheaf.pushforward (ModuleCat R) f).obj (I.X i)
  let e := fiberSectionsComplexIso R f y hf hK I
  dsimp only []
  simp only [HomologicalComplex.comp_f]
  change (𝟙 _) ≫ TopCat.Presheaf.germ A.obj V y hy ≫ G.map (𝟙 A) ≫ e.hom.f i =
        restrictNeighborhoodSection (I.X i) (fiber f y) (preimageOpen f y V hy)
  let g := TopCat.Presheaf.germ A.obj V y hy
  have hm : G.map (𝟙 A) ≫ e.hom.f i = e.hom.f i :=
    (congrArg (fun m => m ≫ e.hom.f i) (G.map_id A)).trans (Category.id_comp _)
  calc
    _ = g ≫ (G.map (𝟙 A) ≫ e.hom.f i) := Category.id_comp _
    _ = g ≫ e.hom.f i := congrArg (fun m => g ≫ m) hm
    _ = _ := germ_comp_fiberSectionsComplexIso R f y hf hK I i V hy

#print axioms directImageFiberGerm_f

end CodexAIGC.ProperBaseChange
