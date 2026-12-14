import CodexAIGCGenericEOneComparisonDifferential
import CodexAIGCComparisonMappedRealization

/-! Prepared, unverified canonical E1/GrW cohomology realization coherence.
It applies to the complete κ zigzag, including inverse tail arrows. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K]

def gradedCohomologyFunctor (a n : ℤ) : BoundedWeightedCochain K ⥤ ModuleCat K :=
  gradedFunctor a ⋙ Comparison.BoundedCochain.cohomologyFunctor (ModuleCat K) n

def eOneHomologyNatIso (a n : ℤ) :
    eOneFunctor (K:=K) a n ≅ gradedCohomologyFunctor a n :=
  NatIso.ofComponents (fun C => C.weighted.eOneComplexHomologyIso a n)
    (fun f => eOneHomology_naturality f a n)

theorem filteredQuasiIso_inverted_gradedCohomology (a n : ℤ) :
    (filteredQuasiIso (K:=K)).IsInvertedBy (gradedCohomologyFunctor a n) := by
  intro C D f hf
  letI : QuasiIso (f.weightGradedMap a) := hf a
  change IsIso (HomologicalComplex.homologyMap (f.weightGradedMap a) n)
  exact (quasiIsoAt_iff_isIso_homologyMap (f.weightGradedMap a) n).mp inferInstance

/-- Mapping κ to GrW then realizing actual cohomology is precisely the
same κ realized on E1 and conjugated by the canonical E1 homology maps. -/
theorem eOneComparison_gradedCohomology {C D : BoundedWeightedCochain K}
    (b : Comparison.PseudoMorphism (filteredQuasiIso (K:=K)) C D) (a n : ℤ) :
    (C.weighted.eOneComplexHomologyIso a n).hom ≫
      Comparison.BoundedCochain.comparisonCohomologyMap (ModuleCat K)
        (b.map (gradedFunctor a) (fun _ hf => hf a)) n =
    b.realize (eOneFunctor a n) (filteredQuasiIso_inverted_eOne a n) ≫
      (D.weighted.eOneComplexHomologyIso a n).hom := by
  have hs := b.realize_naturality (eOneHomologyNatIso a n).hom
    (filteredQuasiIso_inverted_eOne a n)
    (filteredQuasiIso_inverted_gradedCohomology a n)
  have hm := b.realize_map (gradedFunctor a) (fun _ hf => hf a)
    (Comparison.BoundedCochain.cohomologyFunctor (ModuleCat K) n)
    (Comparison.BoundedCochain.quasiIso_inverted_cohomology (ModuleCat K) n)
    (filteredQuasiIso_inverted_gradedCohomology a n)
  change (C.weighted.eOneComplexHomologyIso a n).hom ≫
      b.realize (gradedCohomologyFunctor a n)
        (filteredQuasiIso_inverted_gradedCohomology a n) = _ at hs
  exact (congrArg (fun f => (C.weighted.eOneComplexHomologyIso a n).hom ≫ f) hm).trans hs
end CodexAIGC.MixedHodge.BoundedWeightedCochain
