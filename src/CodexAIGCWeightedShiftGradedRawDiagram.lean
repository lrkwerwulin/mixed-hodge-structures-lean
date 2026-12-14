import CodexAIGCWeightedTateRestrictionShiftSquare
import CodexAIGCComparisonNaturalTransformations
import CodexAIGCComparisonAppendHom
import CodexAIGCCoefficientAugmentedNaturality

/-! Prepared, unverified: the actual raw graded weight-shift diagram, including
its quotient/restriction endpoint, and the true scalar augmentation square. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)

def shiftedGradedEndpoint (D : BoundedWeightedCochain S) (s a : ℤ) :
    (gradedFunctor (K:=K) a).obj ((restrict f D).weightReindex s) ⟶
      (restrictBoundedCochain f).obj ((D.weightReindex s).graded a) :=
  (gradedFunctor a).map (weightShiftRestrictionIso f D s).hom ≫
    (restrictedGradedBoundedIso f (D.weightReindex s) a).hom

instance shiftedGradedEndpoint_isIso (D : BoundedWeightedCochain S) (s a : ℤ) :
    IsIso (shiftedGradedEndpoint f D s a) := by
  unfold shiftedGradedEndpoint
  infer_instance

private theorem boundedIso_quasiIso {X Y : BoundedCochain (ModuleCat K)} (e : X ≅ Y) :
    BoundedCochain.quasiIso (ModuleCat K) e.hom := by
  let E := (BoundedCochain.forget (ModuleCat K)).mapIso e
  exact inferInstanceAs (QuasiIso E.hom)
variable {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}

def shiftedGradedComparison
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D)) (s a : ℤ) :
    SourceLinearCoefficientPseudoMorphism f ((C.weightReindex s).graded a)
      ((D.weightReindex s).graded a) :=
  (b.map (weightReindexFunctor s ⋙ gradedFunctor a)
    (fun g hg => weightReindex_filteredQuasiIso g hg s a)).postcompose
      (shiftedGradedEndpoint f D s a) (boundedIso_quasiIso (asIso (shiftedGradedEndpoint f D s a)))

def unshiftedGradedComparison
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D)) (a : ℤ) :
    SourceLinearCoefficientPseudoMorphism f (C.graded a) (D.graded a) :=
  (b.map (gradedFunctor a) (fun _g hg => hg a)).postcompose
    (restrictedGradedBoundedIso f D a).hom (boundedIso_quasiIso (restrictedGradedBoundedIso f D a))

def shiftedGradedBasisHom
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D)) (s a : ℤ) :
    PseudoMorphism.Hom (shiftedGradedComparison f b s a)
      (unshiftedGradedComparison f b (a+s)) := by
  let h := PseudoMorphism.mapNaturalHom
    (V:=BoundedCochain.quasiIso (ModuleCat K))
    (weightReindexFunctor s ⋙ gradedFunctor a) (gradedFunctor (a+s))
    (fun g hg => weightReindex_filteredQuasiIso g hg s a)
    (fun _g hg => hg (a+s)) (weightReindexGradedNatIso s a).hom b
  exact h.postcompose (shiftedGradedEndpoint f D s a) (boundedIso_quasiIso (asIso (shiftedGradedEndpoint f D s a)))
    (restrictedGradedBoundedIso f D (a+s)).hom (boundedIso_quasiIso (restrictedGradedBoundedIso f D (a+s)))
    ((restrictBoundedCochain f).map (weightReindexGradedBoundedIso D s a).hom)
    (weightShiftRestriction_graded_square f D s a)

theorem shiftedGradedAugmentation_basis_square
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))
    (hf : f.Flat) (s a n : ℤ) :
    (ModuleCat.extendScalars f).map
      (HomologicalComplex.homologyMap (weightReindexGradedBoundedIso C s a).hom n) ≫
      (unshiftedGradedComparison f b (a+s)).augmentedCohomologyMap hf n =
    (shiftedGradedComparison f b s a).augmentedCohomologyMap hf n ≫
      HomologicalComplex.homologyMap (weightReindexGradedBoundedIso D s a).hom n := by
  exact SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap_square hf
    (shiftedGradedBasisHom f b s a) (weightReindexGradedBoundedIso D s a).hom rfl n

end CodexAIGC.MixedHodge.BoundedWeightedCochain
