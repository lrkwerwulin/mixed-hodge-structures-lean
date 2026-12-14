import CodexAIGCTotalWeightedAugmentationPostcompose
import CodexAIGCWeightedTateQuasiIso

/-! Erasing weight reindexing on actual scalar cohomology is a proved
functor identity. Full raw kappa realization respects this identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℂ]

def totalScalarCohomologyFunctor (n : ℤ) : BoundedWeightedCochain K ⥤ ModuleCat ℂ :=
  scalarWeightedFunctor ⋙ weightedCohomologyFunctor n

theorem totalScalarCohomologyFunctor_inverts (n : ℤ) :
    (filteredQuasiIso (K:=K)).IsInvertedBy (totalScalarCohomologyFunctor (K:=K) n) := by
  intro C D g hg
  exact filteredQuasiIso_inverted_weightedCohomology n (scalarWeightedFunctor.map g)
    (scalarWeightedMap_filteredQuasiIso g hg)

theorem weightReindex_totalScalarCohomologyFunctor (s n : ℤ) :
    weightReindexFunctor (K:=K) s ⋙ totalScalarCohomologyFunctor n =
      totalScalarCohomologyFunctor n := rfl

theorem weightReindex_totalScalar_realize {C D : BoundedWeightedCochain K}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C D) (s n : ℤ) :
    (b.map (weightReindexFunctor s)
      (fun g hg => weightReindex_filteredQuasiIso g hg s)).realize
        (totalScalarCohomologyFunctor n) (totalScalarCohomologyFunctor_inverts n) =
      b.realize (totalScalarCohomologyFunctor n) (totalScalarCohomologyFunctor_inverts n) := by
  let hF := totalScalarCohomologyFunctor_inverts (K:=K) n
  let hs : (filteredQuasiIso (K:=K)).IsInvertedBy
      (weightReindexFunctor s ⋙ totalScalarCohomologyFunctor n) := by
    intro C D g hg
    exact hF ((weightReindexFunctor s).map g) (weightReindex_filteredQuasiIso g hg s)
  exact PseudoMorphism.realize_map (weightReindexFunctor s)
    (fun g hg => weightReindex_filteredQuasiIso g hg s) (totalScalarCohomologyFunctor n)
    hF hs b

end CodexAIGC.MixedHodge.BoundedWeightedCochain
