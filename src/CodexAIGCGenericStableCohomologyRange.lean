import CodexAIGCGenericEquivSquareRange

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.WeightedCochainComplex.Map
variable {K : Type v} [Field K] {C D : WeightedCochainComplex.{u} K}

theorem stablePageGradedHomologyEquiv_range (f : Map C D) (a n : ℤ) :
    (LinearMap.range (f.stablePageMap a n)).map
      (D.stablePageGradedHomologyEquiv a n).toLinearMap =
        LinearMap.range (f.cohomologyGradedMap a n) :=
  range_map_of_equiv_square (C.stablePageGradedHomologyEquiv a n)
    (D.stablePageGradedHomologyEquiv a n) _ _
      (f.stablePageGradedHomologyEquiv_natural a n)

end CodexAIGC.MixedHodge.WeightedCochainComplex.Map