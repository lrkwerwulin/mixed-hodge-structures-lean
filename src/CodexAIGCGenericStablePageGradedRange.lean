import CodexAIGCGenericStableCohomologyRange

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.WeightedCochainComplex.Map
variable {K : Type v} [Field K] {C D : WeightedCochainComplex.{u} K}

theorem pageGradedHomologyEquiv_range (f : Map C D) (r : ℕ) (a n : ℤ)
    (hZ : C.spectralCycles r a n=C.stableCycles a n)
    (hB : C.spectralBoundaries r a n=C.stableBoundaries a n)
    (hZ' : D.spectralCycles r a n=D.stableCycles a n)
    (hB' : D.spectralBoundaries r a n=D.stableBoundaries a n) :
    (LinearMap.range (f.spectralMap r a n)).map
      (D.pageGradedHomologyEquiv r a n hZ' hB').toLinearMap =
        LinearMap.range (f.cohomologyGradedMap a n) := by
  apply range_map_of_equiv_square (C.pageGradedHomologyEquiv r a n hZ hB)
    (D.pageGradedHomologyEquiv r a n hZ' hB')
  apply LinearMap.ext
  intro x
  have hp := LinearMap.congr_fun (f.pageStabilityEquiv_natural r a n hZ hB hZ' hB') x
  have hn := LinearMap.congr_fun (f.stablePageGradedHomologyEquiv_natural a n)
    (C.pageStabilityEquiv r a n hZ hB x)
  exact (congrArg (D.stablePageGradedHomologyEquiv a n) hp).trans hn

end CodexAIGC.MixedHodge.WeightedCochainComplex.Map