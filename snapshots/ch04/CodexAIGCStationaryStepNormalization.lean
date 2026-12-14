import CodexAIGCSpectralStepClasses
import CodexAIGCGradedSubspaceEquivalence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
namespace CodexAIGC.StationaryStepNormalization
open MixedHodge
variable {K : Type} [Field K] (C : WeightedCochainComplex.{0} K)

def toStep (a n : ℤ) : (C.weightSubcomplex a).homology n →ₗ[K] (C.cohomologyWeight n).step a :=
  ((homologyMap (C.weightInclusion a).chainMap n).hom).codRestrict _ (by
    intro x
    rw [C.cohomologyWeight_eq_range_inclusion a n]
    refine ⟨x,?_⟩
    exact LinearMap.congr_fun ((C.weightInclusion a).cohomologyLinear_eq_homologyMap n) x)

def toPage (a n : ℤ) : (C.weightSubcomplex a).homology n →ₗ[K] C.SpectralPage 1 a n :=
  (C.eOneComplexHomologyIso a n).inv.hom.comp (homologyMap (SpectralEOneCycleDictionary.projection C a) n).hom

theorem normalized (h : StationarySpectralConvergence.ZeroDifferentials C) (a n : ℤ) :
    (StationarySpectralConvergence.oneToGraded h a n).toLinearMap.comp (toPage C a n) =
      (gradedClass ((C.cohomologyWeight n).step a) ((C.cohomologyWeight n).step (a-1))).comp (toStep C a n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (CochainDirectSum.zeroWeighted (C.weightSubcomplex a)).cohomologyProjection_surjective n x
  let w := SpectralEOneCycleDictionary.liftCycle C a n v
  have hp : toPage C a n ((CochainDirectSum.zeroWeighted (C.weightSubcomplex a)).cohomologyProjection n v) =
      StationarySpectralClasses.cycleClass 1 w := by
    have hh := SpectralEOneCycleDictionary.projection_cycle C a n v
    change (C.eOneComplexHomologyIso a n).inv.hom _ = _
    exact (congrArg (fun z => (C.eOneComplexHomologyIso a n).inv.hom z) hh).trans
      (CategoryTheory.Iso.hom_inv_id_apply _ _)
  change StationarySpectralConvergence.oneToGraded h a n (toPage C a n _) = gradedClass _ _ _
  calc
   _ = StationarySpectralConvergence.oneToGraded h a n (StationarySpectralClasses.cycleClass 1 w) :=
     congrArg (StationarySpectralConvergence.oneToGraded h a n) hp
   _ = C.stableToGradedMap a n w := StationarySpectralClasses.oneToGraded_cycle h w
   _ = _ := by
     apply congrArg (gradedClass ((C.cohomologyWeight n).step a) ((C.cohomologyWeight n).step (a-1)))
     apply Subtype.ext
     exact (SpectralStepClasses.inclusion_cycle C a n v).symm

end CodexAIGC.StationaryStepNormalization
