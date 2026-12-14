import CodexAIGCGenericAugmentedWeightedCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K]

def forgetComparison {C D : BoundedWeightedCochain K}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C D) :
    Comparison.BoundedCochain.PseudoMorphism (ModuleCat K) (forget.obj C) (forget.obj D) :=
  b.map forget (fun g hg => unfiltered_quasiIso_of_filtered g hg)

theorem forgetComparison_cohomology {C D : BoundedWeightedCochain K}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C D) (n : ℤ) :
    Comparison.BoundedCochain.comparisonCohomologyMap (ModuleCat K) (forgetComparison b) n =
      b.realize (weightedCohomologyFunctor n) (filteredQuasiIso_inverted_weightedCohomology n) := by
  exact b.realize_map forget (fun g hg => unfiltered_quasiIso_of_filtered g hg)
    (Comparison.BoundedCochain.cohomologyFunctor (ModuleCat K) n)
    (Comparison.BoundedCochain.quasiIso_inverted_cohomology (ModuleCat K) n)
    (filteredQuasiIso_inverted_weightedCohomology n)

variable [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarWeightedFunctor_forget :
    (scalarWeightedFunctor (K:=K)) ⋙ forget =
      forget ⋙ extendBoundedCochain (algebraMap K ℂ) := rfl

end CodexAIGC.MixedHodge.BoundedWeightedCochain