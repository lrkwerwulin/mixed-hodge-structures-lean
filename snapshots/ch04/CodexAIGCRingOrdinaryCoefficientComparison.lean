import CodexAIGCRingIntegerCochainCoefficient
import CodexAIGCRingRestrictedCochainAcyclic

/-! The selected ordinary/continuous comparison commutes with the actual
ordinary coefficient comparison. The flatness premise is exactly the
existing ordinary API premise; no scalar comparison is asserted invertible. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.RingCochainCoefficient
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.RingContinuousSingular MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
variable (T : TopCat.{0}) [MetrizableSpace T] (hLC : LocallyContractibleSpace T)

/-- Acyclic computation of the existing coefficient map, with the actual
constant augmentation and the actual source-linear cochain mate. -/
theorem ordinaryCoefficient_sections (hf : σ.Flat) (k : ℤ) :
    (ModuleCat.extendScalars σ).map (ordinarySectionsComputationIso R T hLC k).hom ≫
        CodexAIGC.RingScalarMateSections.sourceLinearSectionsMate T σ (coefficientPlus σ T) k =
      ordinaryCoefficientComparison T σ hf k ≫ (ordinarySectionsComputationIso S T hLC k).hom := by
  have ha := ordinaryCoefficient_augmented_square σ T hf k
  have hb := CodexAIGC.RingScalarMateSections.sourceLinearSheafMate_acyclic_square T σ hf
    (coefficientPlus σ T)
    (nativeContinuousSingularSheafTerm_globalSectionsAcyclic R (M := T))
    (nativeContinuousSingularSheafTerm_globalSectionsAcyclic S (M := T))
    (restrictedContinuousPlusTerm_acyclic σ T) k
  change (ModuleCat.extendScalars σ).map
      ((hypercohomologyComparisonFunctor T R k).map (augmentationPlus T R) ≫
        (nativeAcyclicHypercohomologyComputedIso R T (cochainPlus T R)
          (nativeContinuousSingularSheafTerm_globalSectionsAcyclic R (M := T)) k).hom) ≫
      CodexAIGC.RingScalarMateSections.sourceLinearSectionsMate T σ (coefficientPlus σ T) k =
    ordinaryCoefficientComparison T σ hf k ≫
      ((hypercohomologyComparisonFunctor T S k).map (augmentationPlus T S) ≫
        (nativeAcyclicHypercohomologyComputedIso S T (cochainPlus T S)
          (nativeContinuousSingularSheafTerm_globalSectionsAcyclic S (M := T)) k).hom)
  rw [Functor.map_comp, Category.assoc, hb, ← Category.assoc]
  let d := (nativeAcyclicHypercohomologyComputedIso S T (cochainPlus T S)
    (nativeContinuousSingularSheafTerm_globalSectionsAcyclic S (M := T)) k).hom
  exact (congrArg (fun v => v ≫ d) ha).trans (Category.assoc _ _ d)

/-- Exact compatibility with the selected comparison, in every integer degree.
The raw mate is fixed by its value on every actual simplex generator. -/
theorem rawCohomologyIsoOrdinary_coefficient (hf : σ.Flat) (k : ℤ) :
    (ModuleCat.extendScalars σ).map (rawCohomologyIsoOrdinary R hLC k).hom ≫
        ordinaryCoefficientComparison T σ hf k =
      integerRawCoefficientMate σ T k ≫ (rawCohomologyIsoOrdinary S hLC k).hom := by
  apply (cancel_mono (ordinarySectionsComputationIso S T hLC k).hom).mp
  calc
    _ = (ModuleCat.extendScalars σ).map (rawCohomologyIsoOrdinary R hLC k).hom ≫
        ((ModuleCat.extendScalars σ).map (ordinarySectionsComputationIso R T hLC k).hom ≫
          CodexAIGC.RingScalarMateSections.sourceLinearSectionsMate T σ (coefficientPlus σ T) k) := by
      rw [Category.assoc, ← ordinaryCoefficient_sections σ T hLC hf k]
    _ = (ModuleCat.extendScalars σ).map (homologyMap (integerNativeGlobalUnit R T) k) ≫
        CodexAIGC.RingScalarMateSections.sourceLinearSectionsMate T σ (coefficientPlus σ T) k := by
      rw [← Category.assoc, ← Functor.map_comp, rawCohomologyIsoOrdinary_native_unit]
    _ = integerRawCoefficientMate σ T k ≫ homologyMap (integerNativeGlobalUnit S T) k :=
      integerRawCoefficientMate_unit σ T k
    _ = _ := by rw [Category.assoc, rawCohomologyIsoOrdinary_native_unit]

end CodexAIGC.RingCochainCoefficient

#print axioms CodexAIGC.RingCochainCoefficient.ordinaryCoefficient_sections
#print axioms CodexAIGC.RingCochainCoefficient.rawCohomologyIsoOrdinary_coefficient
