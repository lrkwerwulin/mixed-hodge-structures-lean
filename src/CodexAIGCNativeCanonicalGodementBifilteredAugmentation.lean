import CodexAIGCNativeCanonicalGodementFilteredAugmentation
import CodexAIGCExactAugmentationGradedHodgeArrows

/-! Actual: canonical Godement augmentation preserves both
actual filtrations and the intersection-image Hodge filtration on each
actual weight quotient. No preservation or filtered-QI output is input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex CochainComplex
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open ExactFunctorFiltrations NativeGodement NativeModuleSheaves
variable {R : Type} [CommRing R] {X : TopCat}
local instance : PreservesFiniteLimits (totalResolutionFunctor R X) :=
  Functor.preservesFiniteLimits_of_preservesHomology _
local instance : (totalResolutionFunctor R X).PreservesMonomorphisms := by
  infer_instance

def BoundedBifiltered.forgetHodge (C : BoundedBifiltered R X) : BoundedFiltered R X :=
  ⟨C.complex,C.boundedBelow,C.weight⟩

def BoundedBifiltered.canonicalGodementWeightedAugmentation
    (C : BoundedBifiltered R X) (N : ℤ) [C.complex.IsStrictlyGE N] :
    WeightedMap C.forgetHodge (C.godementTotalWithBound N).forgetHodge := by
  letI : C.forgetHodge.complex.IsStrictlyGE N := inferInstanceAs (C.complex.IsStrictlyGE N)
  exact C.forgetHodge.canonicalGodementWeightedAugmentation N

def BoundedBifiltered.canonicalGodementHodgeArrow
    (C : BoundedBifiltered R X) (N p : ℤ) [C.complex.IsStrictlyGE N] :
    (C.hodge.step p : Complex R X) ⟶
      ((C.godementTotalWithBound N).hodge.step p : Complex R X) :=
  augmentationSubobjectArrow (totalResolutionFunctor R X)
    (nativeGodementTotalAugmentation R X) (C.hodge.step p)

@[reassoc] lemma BoundedBifiltered.canonicalGodementHodgeArrow_arrow
    (C : BoundedBifiltered R X) (N p : ℤ) [C.complex.IsStrictlyGE N] :
    C.canonicalGodementHodgeArrow N p ≫
      ((C.godementTotalWithBound N).hodge.step p).arrow =
    (C.hodge.step p).arrow ≫ (nativeGodementTotalAugmentation R X).app C.complex :=
  augmentationSubobjectArrow_arrow (totalResolutionFunctor R X)
    (nativeGodementTotalAugmentation R X) (C.hodge.step p)

instance BoundedBifiltered.canonicalGodementHodgeArrow_quasiIso
    (C : BoundedBifiltered R X) (N p : ℤ) [C.complex.IsStrictlyGE N] :
    QuasiIso (C.canonicalGodementHodgeArrow N p) := by
  have h : QuasiIso (C.canonicalGodementHodgeArrow N p ≫
      (mappedSubobjectIso (totalResolutionFunctor R X) (C.hodge.step p)).hom) := by
    change QuasiIso (augmentationSubobjectArrow (totalResolutionFunctor R X)
      (nativeGodementTotalAugmentation R X) (C.hodge.step p) ≫ _)
    simp only [augmentationSubobjectArrow,Category.assoc,Iso.inv_hom_id,
      Category.comp_id]
    exact nativeGodementTotalAugmentation_quasiIso R X (C.hodge.step p : Complex R X)
  exact (quasiIso_iff_comp_right _
    (mappedSubobjectIso (totalResolutionFunctor R X) (C.hodge.step p)).hom).mp h

def BoundedBifiltered.canonicalGodementGradedHodgeArrow
    (C : BoundedBifiltered R X) (N a p : ℤ) [C.complex.IsStrictlyGE N] :
    (C.gradedHodgeStep a p : Complex R X) ⟶
      ((C.godementTotalWithBound N).gradedHodgeStep a p : Complex R X) :=
  augmentationSubquotientHodgeArrow (totalResolutionFunctor R X)
    (nativeGodementTotalAugmentation R X) (C.weight.step (a-1)) (C.weight.step a)
    (C.hodge.step p) (C.weight.monotone (by omega))

@[reassoc] lemma BoundedBifiltered.canonicalGodementGradedHodgeArrow_arrow
    (C : BoundedBifiltered R X) (N a p : ℤ) [C.complex.IsStrictlyGE N] :
    C.canonicalGodementGradedHodgeArrow N a p ≫
        ((C.godementTotalWithBound N).gradedHodgeStep a p).arrow =
    (C.gradedHodgeStep a p).arrow ≫
      (C.canonicalGodementWeightedAugmentation N).gradedMap a := by
  simpa only [canonicalGodementGradedHodgeArrow,canonicalGodementWeightedAugmentation,
    BoundedBifiltered.forgetHodge,BoundedFiltered.canonicalGodementWeightedAugmentation,
    BoundedBifiltered.gradedHodgeStep,BoundedBifiltered.godementTotalWithBound,
    Increasing.mapTotal,Decreasing.mapTotal,Increasing.gradedProjection,
    Increasing.gradedInclusion,subquotientHodgeStep,WeightedMap.gradedMap,
    augmentationSubquotientArrow] using
      augmentationSubquotientHodgeArrow_arrow (totalResolutionFunctor R X)
        (nativeGodementTotalAugmentation R X) (C.weight.step (a-1)) (C.weight.step a)
        (C.hodge.step p) (C.weight.monotone (by omega))

theorem BoundedBifiltered.canonicalGodementWeightedAugmentation_filteredQuasiIso
    (C : BoundedBifiltered R X) (N : ℤ) [C.complex.IsStrictlyGE N] :
    FilteredQuasiIso R X (C.canonicalGodementWeightedAugmentation N) := by
  letI : C.forgetHodge.complex.IsStrictlyGE N := inferInstanceAs (C.complex.IsStrictlyGE N)
  exact C.forgetHodge.canonicalGodementWeightedAugmentation_filteredQuasiIso N

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData




