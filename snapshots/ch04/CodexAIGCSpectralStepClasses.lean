import CodexAIGCSpectralEOneCycleDictionary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
namespace CodexAIGC.SpectralStepClasses
open MixedHodge StationarySpectralClasses SpectralEOneCycleDictionary
variable {K : Type} [Field K] (C : WeightedCochainComplex.{0} K)

def sourceCycle {a n : ℤ} (v : C.stableCycles a n) :
    (CochainDirectSum.zeroWeighted (C.weightSubcomplex a)).cochainCycles n :=
  ⟨⟨v.val,v.property.1⟩,by
    apply Subtype.ext
    exact v.property.2⟩

theorem lift_source {a n : ℤ} (v : C.stableCycles a n) :
    liftCycle C a n (sourceCycle C v) = v := by
  apply Subtype.ext
  rfl

theorem inclusion_cycle (a n : ℤ)
    (v : (CochainDirectSum.zeroWeighted (C.weightSubcomplex a)).cochainCycles n) :
    (homologyMap (C.weightInclusion a).chainMap n).hom
      ((CochainDirectSum.zeroWeighted (C.weightSubcomplex a)).cohomologyProjection n v) =
      C.cohomologyProjection n ⟨(liftCycle C a n v).val,(liftCycle C a n v).property.2⟩ := by
  have hp := (C.weightInclusion a).cohomologyLinear_projection n
  rw [(C.weightInclusion a).cohomologyLinear_eq_homologyMap n] at hp
  exact LinearMap.congr_fun hp v

theorem page_surjective (h : StationarySpectralConvergence.ZeroDifferentials C) (a n : ℤ) :
    Function.Surjective (fun x : (C.weightSubcomplex a).homology n =>
      (C.eOneComplexHomologyIso a n).inv.hom ((homologyMap (projection C a) n).hom x)) := by
  intro y
  obtain ⟨w,hw⟩ := cycleClass_surjective h a n y
  let z : (C.weightSubcomplex a).homology n :=
    (C.weightRestrictedComplex a).cohomologyProjection n (sourceCycle C w)
  refine ⟨z,?_⟩
  have hp := projection_cycle C a n (sourceCycle C w)
  rw [lift_source C] at hp
  apply (C.eOneComplexHomologyIso a n).toLinearEquiv.injective
  change (C.eOneComplexHomologyIso a n).hom.hom
    ((C.eOneComplexHomologyIso a n).inv.hom ((homologyMap (projection C a) n).hom z)) =
      (C.eOneComplexHomologyIso a n).hom.hom y
  rw [CategoryTheory.Iso.inv_hom_id_apply]
  exact hp.trans (congrArg (fun z => (C.eOneComplexHomologyIso a n).hom.hom z) hw)

end CodexAIGC.SpectralStepClasses
