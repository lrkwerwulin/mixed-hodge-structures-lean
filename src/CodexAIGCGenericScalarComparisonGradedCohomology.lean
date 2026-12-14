import CodexAIGCGenericWeightedScalarQuasiIso
import CodexAIGCGenericScalarGradedCohomologyFunctor
import CodexAIGCComparisonFunctorTransport
import CodexAIGCComparisonMappedRealization

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem filteredQuasiIso_inverted_scalarGradedCohomology (a n : ℤ) :
    (filteredQuasiIso (K:=K)).IsInvertedBy
      (scalarWeightedFunctor ⋙ cohomologyWeightGradedFunctor a n) := by
  intro C D f hf
  exact filteredQuasiIso_inverted_cohomologyWeightGraded a n (scalarWeightedMap f)
    (scalarWeightedMap_filteredQuasiIso f hf)

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem filteredQuasiIso_inverted_gradedCohomologyScalar (a n : ℤ) :
    (filteredQuasiIso (K:=K)).IsInvertedBy
      (cohomologyWeightGradedFunctor a n ⋙ ModuleCat.extendScalars (algebraMap K ℂ)) := by
  intro C D f hf
  letI := filteredQuasiIso_inverted_cohomologyWeightGraded a n f hf
  change IsIso ((ModuleCat.extendScalars (algebraMap K ℂ)).map
    ((cohomologyWeightGradedFunctor a n).map f))
  infer_instance

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarComparison_gradedCohomology_square {C D : BoundedWeightedCochain K}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C D) (a n : ℤ) :
    (scalarCohomologyGradedNativeEquiv C a n).toModuleIso.hom ≫
      (ModuleCat.extendScalars (algebraMap K ℂ)).map
        (b.realize (cohomologyWeightGradedFunctor a n)
          (filteredQuasiIso_inverted_cohomologyWeightGraded a n)) =
    (b.map scalarWeightedFunctor (fun g hg => scalarWeightedMap_filteredQuasiIso g hg)).realize
      (cohomologyWeightGradedFunctor a n) (filteredQuasiIso_inverted_cohomologyWeightGraded a n) ≫
      (scalarCohomologyGradedNativeEquiv D a n).toModuleIso.hom := by
  have hn := b.realize_naturality (scalarCohomologyGradedNatIso a n).hom
    (filteredQuasiIso_inverted_scalarGradedCohomology a n)
    (filteredQuasiIso_inverted_gradedCohomologyScalar a n)
  have hp := b.realize_postcomp (cohomologyWeightGradedFunctor a n)
    (filteredQuasiIso_inverted_cohomologyWeightGraded a n)
    (ModuleCat.extendScalars (algebraMap K ℂ))
    (filteredQuasiIso_inverted_gradedCohomologyScalar a n)
  have hm := b.realize_map scalarWeightedFunctor
    (fun g hg => scalarWeightedMap_filteredQuasiIso g hg)
    (cohomologyWeightGradedFunctor a n) (filteredQuasiIso_inverted_cohomologyWeightGraded a n)
    (filteredQuasiIso_inverted_scalarGradedCohomology a n)
  rw [← hp,← hm] at hn
  exact hn

end CodexAIGC.MixedHodge.BoundedWeightedCochain