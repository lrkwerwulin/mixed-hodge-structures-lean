import CodexAIGCModuleSubcomplexFiltrationMaps
import CodexAIGCNativeGodementSectionsNativeWeightGradedIso
import CodexAIGCNativeSheafWeightedMaps

/-! Prepared, unverified: the actual Godement sections functor on weighted
sheaf complexes. Actual ranges transport every layer map, so no weight
preservation or strictness conclusion is supplied as an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory NativeModuleSheaves ModuleSubcomplexFiltrations ExactFunctorFiltrations
variable {K : Type} [Field K] {X : TopCat}

lemma BoundedFiltered.godementSectionsWeighted_step (C : BoundedFiltered K X) (i a : ℤ) :
    ((C.godementSectionsWeighted.weighted.weight i).step a) =
    termRange (mappedSubobject (nativeGodementSectionsComplexFunctor K X)
      (C.weight.step a)) i := by
  classical
  let N := Classical.choose C.boundedBelow
  letI := Classical.choose_spec C.boundedBelow
  change termRange ((C.godementTotalWithBound N).weight.moduleSectionsSteps a) i = _
  rw [C.godementSectionsStep_eq N a]

def WeightedMap.godementSections {C D : BoundedFiltered K X} (g : WeightedMap C D) :
    C.godementSectionsWeighted ⟶ D.godementSectionsWeighted where
  chainMap := (nativeGodementSectionsComplexFunctor K X).map g.chainMap
  weight_preserves i a := by
    rw [C.godementSectionsWeighted_step, D.godementSectionsWeighted_step]
    exact mappedTermRange_map_le_of_arrow_square
      (nativeGodementSectionsComplexFunctor K X) (C.weight.step a) (D.weight.step a)
      g.chainMap (g.weightMap a) (g.comm a) i

def godementSectionsWeightedFunctor :
    BoundedFiltered K X ⥤ BoundedWeightedCochain K where
  obj C := C.godementSectionsWeighted
  map g := g.godementSections
  map_id C := by
    apply WeightedCochainComplex.Map.ext
    exact (nativeGodementSectionsComplexFunctor K X).map_id C.complex
  map_comp g h := by
    apply WeightedCochainComplex.Map.ext
    exact (nativeGodementSectionsComplexFunctor K X).map_comp g.chainMap h.chainMap

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
