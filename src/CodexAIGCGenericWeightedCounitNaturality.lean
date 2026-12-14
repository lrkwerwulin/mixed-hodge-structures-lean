import CodexAIGCGenericWeightedScalarCounit
import CodexAIGCCoefficientCounitNaturality

/-! Prepared: actual weighted extension/restriction counit naturality. -/
noncomputable section
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {D E : BoundedWeightedCochain ℂ}

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarWeightedCounit_naturality (g : D ⟶ E) :
    scalarWeightedFunctor.map ((restrictFunctor (algebraMap K ℂ)).map g) ≫
      scalarWeightedCounit E = scalarWeightedCounit D ≫ g := by
  apply WeightedCochainComplex.Map.ext
  exact coefficientCounit_naturality (algebraMap K ℂ) (forget.map g)

end CodexAIGC.MixedHodge.BoundedWeightedCochain