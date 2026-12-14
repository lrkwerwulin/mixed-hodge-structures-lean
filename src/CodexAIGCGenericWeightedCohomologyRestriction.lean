import CodexAIGCGenericStableRestrictionSquare
import CodexAIGCCoefficientRestrictionComplexCohomology
import CodexAIGCGenericWeightedCohomologyFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  (D : BoundedWeightedCochain S)

theorem restrictedCohomology_projection (n : ℤ)
    (x : (restrict f D).weighted.cochainCycles n) :
    (mappedCohomologyIso (ModuleCat.restrictScalars f) D.weighted.complex n).hom
      ((restrict f D).weighted.cohomologyProjection n x) =
        D.weighted.cohomologyProjection n ⟨x.val,x.property⟩ := by
  have hp := LinearMap.congr_fun
    (ModuleCat.hom_ext_iff.mp (CoefficientRestrictionCohomology.cohomologyProjection_square
      f D.weighted.complex n)) x
  have hx : CoefficientRestrictionCohomology.shortCyclesEquiv f
      (D.weighted.complex.sc' (n-1) n (n+1)) x = ⟨x.val,x.property⟩ := by
    apply Subtype.ext
    exact CoefficientRestrictionCohomology.shortCyclesEquiv_value f (D.weighted.complex.sc' (n-1) n (n+1)) x
  change (mappedCohomologyIso (ModuleCat.restrictScalars f) D.weighted.complex n).hom
      ((restrict f D).weighted.cohomologyProjection n x) =
    D.weighted.cohomologyProjection n
      (CoefficientRestrictionCohomology.shortCyclesEquiv f
        (D.weighted.complex.sc' (n-1) n (n+1)) x) at hp
  exact hp.trans (congrArg (D.weighted.cohomologyProjection n) hx)


theorem restrictedCohomology_weight_iff (n a : ℤ)
    (x : (restrict f D).weighted.complex.homology n) :
    (mappedCohomologyIso (ModuleCat.restrictScalars f) D.weighted.complex n).hom x ∈
      (D.weighted.cohomologyWeight n).step a ↔
    x ∈ ((restrict f D).weighted.cohomologyWeight n).step a := by
  constructor
  · rintro ⟨v,hv,hvx⟩
    let vR : (restrict f D).weighted.cochainCycles n := ⟨v.val,v.property⟩
    have he : (mappedCohomologyIso (ModuleCat.restrictScalars f) D.weighted.complex n).hom
        ((restrict f D).weighted.cohomologyProjection n vR) =
      (mappedCohomologyIso (ModuleCat.restrictScalars f) D.weighted.complex n).hom x :=
      (restrictedCohomology_projection f D n vR).trans hvx
    have he' := (mappedCohomologyIso (ModuleCat.restrictScalars f) D.weighted.complex n).toLinearEquiv.injective he
    exact ⟨vR,hv,he'⟩
  · rintro ⟨v,hv,rfl⟩
    rw [restrictedCohomology_projection]
    exact ⟨⟨v.val,v.property⟩,hv,rfl⟩

end CodexAIGC.MixedHodge.BoundedWeightedCochain