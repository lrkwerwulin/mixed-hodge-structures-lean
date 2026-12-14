import CodexAIGCMonicCochainHomologyRange
import CodexAIGCModuleSubcomplexRangeRestrictionTransport
import CodexAIGCNativeGodementHypercohomologyImages
import CodexAIGCNativeGodementSectionsStepComposition
import CodexAIGCPetersSteenbrinkCh04Sec01Statements

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.GodementWeightImage
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.NativeSheafFilteredComplexData MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.ModuleSubcomplexFiltrations MixedHodge.ExactFunctorFiltrations
variable {K : Type} [Field K] {X : TopCat}

theorem term_step (C : BoundedFiltered K X) (N : ℤ) [C.complex.IsStrictlyGE N]
    (i a : ℤ) :
    ((C.godementSectionsWeightedWithBound N).weighted.weight i).step a =
      termRange (mappedSubobject (nativeGodementSectionsComplexFunctor K X)
        (C.weight.step a)) i := by
  change termRange ((C.godementTotalWithBound N).weight.moduleSectionsSteps a) i = _
  rw [C.godementSectionsStep_eq]

theorem image (C : BoundedFiltered K X) (N : ℤ) [C.complex.IsStrictlyGE N]
    (n a : ℤ) :
    (hypercohomologyImage (⟨C.complex,C.boundedBelow⟩ : CochainComplex.Plus (ModuleSheaf K X))
      (C.weight.step a) n).map
      (nativeGodementHypercohomologyComputedIso K X ⟨C.complex,C.boundedBelow⟩ n).hom.hom =
    ((C.godementSectionsWeightedWithBound N).weighted.cohomologyWeight n).step a := by
  let A : CochainComplex.Plus (ModuleSheaf K X) := ⟨C.complex,C.boundedBelow⟩
  let u : subcomplexPlus A (C.weight.step a) ⟶ A := ObjectProperty.homMk (C.weight.step a).arrow
  have hr := nativeGodementHypercohomology_range_map K X u n
  let f := (nativeGodementSectionsComplexFunctor K X).map (C.weight.step a).arrow
  letI : Mono f := inferInstance
  calc
   _ = LinearMap.range (homologyMap f n).hom := hr
   _ = _ := by
    change LinearMap.range (homologyMap f n).hom =
      CochainCohomologySubspaces.inducedSubspace
        (C.godementSectionsWeightedWithBound N).weighted.complex n
        (((C.godementSectionsWeightedWithBound N).weighted.weight n).step a)
    rw [term_step,mappedTermRange_eq_range]
    exact MonicCochainHomologyRange.homologyMap_range_eq_inducedSubspace f n

end CodexAIGC.GodementWeightImage
