import CodexAIGCStationarySpectralClasses
import CodexAIGCGenericCohomologyWeightRange
import CodexAIGCCochainCohomologySubspaces

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
namespace CodexAIGC.SpectralEOneCycleDictionary
open MixedHodge StationarySpectralClasses
variable {K : Type} [Field K] (C : WeightedCochainComplex K)

def projection (a : ℤ) : C.weightSubcomplex a ⟶ C.weightGraded a where
  f n := ModuleCat.ofHom (gradedClass ((C.weight n).step a) ((C.weight n).step (a-1)))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

def liftCycle (a n : ℤ)
    (v : (CochainDirectSum.zeroWeighted (C.weightSubcomplex a)).cochainCycles n) :
    C.stableCycles a n :=
  ⟨v.val.val,v.val.property,by
    have h := congrArg Subtype.val v.property
    exact h⟩

theorem one_homology_cycle (a n : ℤ) (v : C.stableCycles a n) :
    (C.eOneComplexHomologyIso a n).hom.hom (cycleClass 1 v) =
      (CochainDirectSum.zeroWeighted (C.weightGraded a)).cohomologyProjection n
        (C.cyclesOneToGradedCycles a n (cycleVector 1 v)) := by
  rfl

theorem projection_cycle (a n : ℤ)
    (v : (CochainDirectSum.zeroWeighted (C.weightSubcomplex a)).cochainCycles n) :
    (homologyMap (projection C a) n).hom
      ((CochainDirectSum.zeroWeighted (C.weightSubcomplex a)).cohomologyProjection n v) =
      (C.eOneComplexHomologyIso a n).hom.hom (cycleClass 1 (liftCycle C a n v)) := by
  let fw := CochainCohomologySubspaces.zeroMap _ _ (projection C a)
  have hp := fw.cohomologyLinear_projection n
  rw [fw.cohomologyLinear_eq_homologyMap n] at hp
  have ht := LinearMap.congr_fun hp v
  change (homologyMap (projection C a) n).hom
    ((CochainDirectSum.zeroWeighted (C.weightSubcomplex a)).cohomologyProjection n v) =
      (CochainDirectSum.zeroWeighted (C.weightGraded a)).cohomologyProjection n
        (fw.cochainCyclesLinear n v) at ht
  exact ht.trans (one_homology_cycle C a n (liftCycle C a n v)).symm

end CodexAIGC.SpectralEOneCycleDictionary
