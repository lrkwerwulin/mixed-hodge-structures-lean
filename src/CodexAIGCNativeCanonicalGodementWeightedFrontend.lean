import CodexAIGCNativeGodementSectionsWeightedFunctor
import CodexAIGCNativeGodementMappedGradedNaturality
import CodexAIGCNativeGodementSectionsBoundedFunctor

/-! Actual: a canonical actual range-weighted Godement
frontend, with layers given directly by the true composite functor.
This removes representative-equality casts from the graded naturality
proof. It still uses the same actual GammaTotG complex and source bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits NativeModuleSheaves
  ModuleSubcomplexFiltrations ExactFunctorFiltrations
variable {K : Type} [Field K] {X : TopCat}

def BoundedFiltered.canonicalGodementWeightSteps (C : BoundedFiltered K X) (a : ℤ) :=
  mappedSubobject (nativeGodementSectionsComplexFunctor K X) (C.weight.step a)

lemma BoundedFiltered.canonicalGodementWeightSteps_monotone (C : BoundedFiltered K X) :
    Monotone C.canonicalGodementWeightSteps :=
  (mappedSubobject_monotone _).comp C.weight.monotone

lemma BoundedFiltered.canonicalGodementWeightSteps_bounded (C : BoundedFiltered K X) (i : ℤ) :
    ∃ a b : ℤ,
      IsZero ((C.canonicalGodementWeightSteps a : CochainComplex (ModuleCat K) ℤ).X i) ∧
      IsIso ((C.canonicalGodementWeightSteps b).arrow.f i) := by
  obtain ⟨N, hN⟩ := C.boundedBelow
  letI := hN
  obtain ⟨a, b, ha, hb⟩ := (C.godementTotalWithBound N).weight.moduleSectionsSteps_bounded i
  refine ⟨a, b, ?_, ?_⟩
  · simpa only [C.godementSectionsStep_eq N,
      BoundedFiltered.canonicalGodementWeightSteps] using ha
  · change IsIso ((mappedSubobject (nativeGodementSectionsComplexFunctor K X)
      (C.weight.step b)).arrow.f i)
    exact Eq.mp (congrArg
      (fun P : Subobject ((nativeGodementSectionsComplexFunctor K X).obj C.complex) =>
        IsIso (P.arrow.f i)) (C.godementSectionsStep_eq N b)) hb

def BoundedFiltered.canonicalGodementWeighted (C : BoundedFiltered K X) :
    BoundedWeightedCochain K where
  weighted := weighted C.canonicalGodementWeightSteps
    C.canonicalGodementWeightSteps_monotone C.canonicalGodementWeightSteps_bounded
  boundedBelow := ((nativeGodementSectionsBoundedFunctor K X).obj
    ⟨C.complex, C.boundedBelow⟩).boundedBelow

def canonicalGodementWeightedFunctor :
    BoundedFiltered K X ⥤ BoundedWeightedCochain K where
  obj C := C.canonicalGodementWeighted
  map g := rangeWeightedMap _ _ _ _ _ _
    ((nativeGodementSectionsComplexFunctor K X).map g.chainMap)
    (godementMappedWeightLayer g) (godementMappedWeightLayer_arrow g)
  map_id C := by
    apply WeightedCochainComplex.Map.ext
    exact (nativeGodementSectionsComplexFunctor K X).map_id C.complex
  map_comp g h := by
    apply WeightedCochainComplex.Map.ext
    exact (nativeGodementSectionsComplexFunctor K X).map_comp g.chainMap h.chainMap

def BoundedFiltered.canonicalGodementGradedIso (C : BoundedFiltered K X) (a : ℤ) :
    C.canonicalGodementWeighted.weighted.weightGraded a ≅
      (nativeGodementSectionsComplexFunctor K X).obj (C.weight.graded a) := by
  classical
  let N := Classical.choose C.boundedBelow
  letI := Classical.choose_spec C.boundedBelow
  exact (categoricalRangeWeightGradedIso C.canonicalGodementWeightSteps
    C.canonicalGodementWeightSteps_monotone C.canonicalGodementWeightSteps_bounded a).symm ≪≫
    C.weight.nativeGodementSectionsGradedIso a N

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
