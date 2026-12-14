import CodexAIGCPetersSteenbrinkCh03Sec03TensorFractions
import CodexAIGCNativeSheafPlusCoefficientAdjunction
import CodexAIGCNativeSheafWeightedMapLift

/-! Inverse image of the actual source-linear comparison zigzags for
the external tensor product in 3.21. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor

open CategoryTheory CategoryTheory.Limits Comparison
open NativeModuleSheaves NativeSheafCoefficients NativeSheafFilteredComplexData

variable (R : Type) [CommRing R] {X Y : TopCat} (p : X ⟶ Y)

def pullbackPlusFunctor : CochainComplex.Plus (ModuleSheaf R Y) ⥤ CochainComplex.Plus (ModuleSheaf R X) where
  obj C := ⟨(pullbackComplex R p).obj C.obj, by sorry⟩
  map f := ObjectProperty.homMk ((pullbackComplex R p).map f.hom)
  map_id C := by
    apply ObjectProperty.hom_ext
    exact (pullbackComplex R p).map_id C.obj
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact (pullbackComplex R p).map_comp f.hom g.hom

theorem pullbackPlusFunctor_quasiIso {C D : CochainComplex.Plus (ModuleSheaf R Y)}
    (f : C ⟶ D) (hf : QuasiIso f.hom) : QuasiIso ((pullbackPlusFunctor R p).map f).hom := by
  sorry

def pullbackWeight {C : Complex R Y} (F : Increasing R Y C) : Increasing R X ((pullbackComplex R p).obj C) where
  step a := pulledBackStep R p (F.step a)
  monotone := by sorry
  degree_lower := by sorry
  degree_upper := by sorry

def pullbackHodge {C : Complex R Y} (F : Decreasing R Y C) : Decreasing R X ((pullbackComplex R p).obj C) where
  step a := pulledBackStep R p (F.step a)
  antitone := by sorry
  degree_lower := by sorry
  degree_upper := by sorry

def pullbackWeighted (C : BoundedFiltered R Y) : BoundedFiltered R X where
  complex := (pullbackComplex R p).obj C.complex
  boundedBelow := ((pullbackPlusFunctor R p).obj C.toPlus).property
  weight := pullbackWeight R p C.weight

def pullbackBifiltered (C : BoundedBifiltered R Y) : BoundedBifiltered R X where
  complex := (pullbackComplex R p).obj C.complex
  boundedBelow := ((pullbackPlusFunctor R p).obj ⟨C.complex, C.boundedBelow⟩).property
  weight := pullbackWeight R p C.weight
  hodge := pullbackHodge R p C.hodge

def pullbackWeightedFunctor : BoundedFiltered R Y ⥤ BoundedFiltered R X where
  obj := pullbackWeighted R p
  map f := WeightedMap.ofFactors ((pullbackComplex R p).map f.chainMap) (by intro a; sorry)
  map_id _ := WeightedMap.ext ((pullbackComplex R p).map_id _)
  map_comp _ _ := WeightedMap.ext ((pullbackComplex R p).map_comp _ _)

theorem pullbackWeightedFunctor_quasiIso {C D : BoundedFiltered R Y}
    (f : C ⟶ D) (hf : FilteredQuasiIso R Y f) :
    FilteredQuasiIso R X ((pullbackWeightedFunctor R p).map f) := by
  sorry

variable {R} {S : Type} [CommRing S] (f : R →+* S)

/-- The actual comparison is the mate of the coefficient restriction
of the inverse-image adjunction unit. -/
def pullbackRestrictSheafMap (C : ModuleSheaf S Y) :
    (TopCat.Sheaf.pullback (ModuleCat R) p).obj ((restrict Y f).obj C) ⟶
      (restrict X f).obj ((TopCat.Sheaf.pullback (ModuleCat S) p).obj C) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) p).homEquiv _ _).symm
    ((restrict Y f).map ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat S) p).unit.app C))

theorem isIso_pullbackRestrictSheafMap (C : ModuleSheaf S Y) : IsIso (pullbackRestrictSheafMap p f C) := by
  sorry

def pullbackRestrictPlusIso (C : CochainComplex.Plus (ModuleSheaf S Y)) :
    (pullbackPlusFunctor R p).obj (restrictPlus Y f C) ≅
      restrictPlus X f ((pullbackPlusFunctor S p).obj C) :=
  ObjectProperty.isoMk _ (HomologicalComplex.Hom.isoOfComponents (fun i => by
    letI := isIso_pullbackRestrictSheafMap p f (C.obj.X i)
    exact asIso (pullbackRestrictSheafMap p f (C.obj.X i))) (by sorry))

def pullbackRestrictWeightedIso (C : BoundedFiltered S Y) :
    pullbackWeighted R p (C.restrictCoefficients f) ≅ (pullbackWeighted S p C).restrictCoefficients f :=
  let e := pullbackRestrictPlusIso p f C.toPlus
  { hom := WeightedMap.ofFactors e.hom.hom (by intro a; sorry)
    inv := WeightedMap.ofFactors e.inv.hom (by intro a; sorry)
    hom_inv_id := by sorry
    inv_hom_id := by sorry }

def pullbackSheafComparison {C : CochainComplex.Plus (ModuleSheaf R Y)}
    {D : CochainComplex.Plus (ModuleSheaf S Y)} (q : SourceLinearSheafComparison Y f C D) :
    SourceLinearSheafComparison X f ((pullbackPlusFunctor R p).obj C) ((pullbackPlusFunctor S p).obj D) :=
  (q.map (pullbackPlusFunctor R p) (pullbackPlusFunctor_quasiIso R p)).postcompose
    (pullbackRestrictPlusIso p f D).hom (by sorry)

def pullbackWeightedComparison {C : BoundedFiltered R Y} {D : BoundedFiltered S Y}
    (q : SourceLinearWeightedSheafComparison f C D) :
    SourceLinearWeightedSheafComparison f (pullbackWeighted R p C) (pullbackWeighted S p D) :=
  (q.map (pullbackWeightedFunctor R p) (pullbackWeightedFunctor_quasiIso R p)).postcompose
    (pullbackRestrictWeightedIso p f D).hom (by sorry)

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
