import CodexAIGCCompactAnalyticOrdinaryCohomologyFinite
import CodexAIGCPetersSteenbrinkCh04Sec02Geometry

/-! Ordinary finite generation for the actual compact SNC intersection
models, including the actual finite disjoint-union model. Compactness is
the existing native closed-intersection/Sigma instance. No algebraic
intersection-model or generic variety cohomology theorem is used. -/
noncomputable section
open CategoryTheory

namespace CodexAIGC.MixedHodge.ContinuousSingular
open PetersSteenbrink.Ch04

theorem compactIntersection_ordinaryCohomologyFinite
    (R : Type) [CommRing R] [IsNoetherianRing R]
    {X : AnalyticManifold} [CompactSpace X.space]
    (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count)) (k : ℤ) :
    Module.Finite R (ordinaryCohomology R (intersectionModel D I).analytic.space k) :=
  compactAnalytic_ordinaryCohomologyFinite R (intersectionModel D I).analytic k

theorem compactStratum_ordinaryCohomologyFinite
    (R : Type) [CommRing R] [IsNoetherianRing R]
    {X : AnalyticManifold} [CompactSpace X.space]
    (D : SimpleNormalCrossingDivisor X) (m : ℕ) (k : ℤ) :
    Module.Finite R (ordinaryCohomology R (multipleIntersectionModel D m).analytic.space k) :=
  compactAnalytic_ordinaryCohomologyFinite R (multipleIntersectionModel D m).analytic k

theorem goodCompactification_integralStratumCohomologyFinite
    {U : SmoothVariety} (C : GoodCompactification U) (m : ℕ) (k : ℤ) :
    Module.Finite ℤ
      (ordinaryCohomology ℤ (multipleIntersectionModel C.divisor.analytic m).analytic.space k) := by
  letI : CompactSpace C.ambient.analytic.space := C.compact
  exact compactStratum_ordinaryCohomologyFinite ℤ C.divisor.analytic m k

end CodexAIGC.MixedHodge.ContinuousSingular

#print axioms CodexAIGC.MixedHodge.ContinuousSingular.compactIntersection_ordinaryCohomologyFinite
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.compactStratum_ordinaryCohomologyFinite
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.goodCompactification_integralStratumCohomologyFinite
