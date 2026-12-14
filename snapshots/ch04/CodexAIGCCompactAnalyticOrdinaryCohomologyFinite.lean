import CodexAIGCCompactAnalyticRawCohomologyFinite
import CodexAIGCAnalyticManifoldLocalTopology
import CodexAIGCRingOrdinaryContinuousComparison

/-! Actual ordinary cohomology finite generation of compact analytic
manifolds. Nonnegative degrees use the selected native raw comparison;
negative degrees use the actual zero terms of the extension from naturals.
This does not assert a coefficient-comparison or pullback square. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.MixedHodge.ContinuousSingular
open PetersSteenbrink.Ch04 RingContinuousSingular

theorem compactAnalytic_ordinaryCohomologyFinite
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (X : AnalyticManifold) [CompactSpace X.space] (k : ℤ) :
    Module.Finite R (ordinaryCohomology R X.space k) := by
  letI : MetrizableSpace X.space := CodexAIGC.AnalyticManifoldLocalTopology.analytic_metrizable X
  have hLC : LocallyContractibleSpace X.space :=
    CodexAIGC.AnalyticManifoldLocalTopology.analytic_locallyContractible X
  cases k with
  | ofNat n =>
      letI : Module.Finite R
          ((coefficientContinuousCochainComplex R (M := X.space)).homology n) := by
        change Module.Finite R
          (((continuousCochainFunctor R).obj (Opposite.op (TopCat.of X.space))).homology n)
        exact compactAnalytic_continuousCochain_homology_finite R X n
      exact Module.Finite.equiv (continuousCohomologyIsoOrdinary R hLC n).toLinearEquiv
  | negSucc n =>
      let C := coefficientContinuousCochainComplex R (M := X.space)
      have hX : IsZero ((integerContinuousCochains R (M := X.space)).X (Int.negSucc n)) := by
        change IsZero ((C.extend ComplexShape.embeddingUpNat).X (Int.negSucc n))
        apply C.isZero_extend_X ComplexShape.embeddingUpNat (Int.negSucc n)
        intro j hj
        change Int.ofNat j = Int.negSucc n at hj
        exact Int.noConfusion hj
      have hH : IsZero ((integerContinuousCochains R (M := X.space)).homology (Int.negSucc n)) :=
        (HomologicalComplex.ExactAt.of_isZero hX).isZero_homology
      letI := ModuleCat.subsingleton_of_isZero hH
      letI : Module.Finite R
          ((integerContinuousCochains R (M := X.space)).homology (Int.negSucc n)) := by
        infer_instance
      exact Module.Finite.equiv (rawCohomologyIsoOrdinary R hLC (Int.negSucc n)).toLinearEquiv

theorem compactAnalytic_integralOrdinaryCohomologyFinite
    (X : AnalyticManifold) [CompactSpace X.space] (k : ℤ) :
    Module.Finite ℤ (ordinaryCohomology ℤ X.space k) :=
  compactAnalytic_ordinaryCohomologyFinite ℤ X k

end CodexAIGC.MixedHodge.ContinuousSingular

#print axioms CodexAIGC.MixedHodge.ContinuousSingular.compactAnalytic_ordinaryCohomologyFinite
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.compactAnalytic_integralOrdinaryCohomologyFinite
