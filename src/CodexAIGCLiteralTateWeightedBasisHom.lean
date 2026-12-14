import CodexAIGCLiteralTateWeightedComparison
import CodexAIGCComparisonAppendHom

/-! Prepared, unverified: the entire literal beta tensor diagram maps to
its basis-normalized shifted diagram, including both actual endpoint arrows
and all intermediate/backwards kappa data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain ℂ}

def literalTateBasisHom
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))
    (k : ℤ) : PseudoMorphism.Hom (literalTateComparison b k) (tateComparison b k) := by
  let h0 := b.mapNaturalHom (RationalTateTensor.weightedFunctor k)
    (weightReindexFunctor (2*k))
    (fun f hf => RationalTateTensor.weightedFunctor_filteredQuasiIso f hf k)
    (fun f hf => weightReindex_filteredQuasiIso f hf (2*k))
    (RationalTateTensor.weightedBasisNatIso (K:=K) k).hom
  let h1 := h0.postcompose (literalTateTargetIso (K:=K) D k).hom
    (filteredQuasiIso_of_isIso _) (tateReindexTargetIso (K:=K) D k).hom
    (filteredQuasiIso_of_isIso _) (𝟙 _) (by
      change (RationalTateTensor.boundedBasisIso (restrict (algebraMap K ℂ) D) k).hom ≫
        (tateReindexTargetIso (K:=K) D k).hom =
          ((RationalTateTensor.boundedBasisIso (restrict (algebraMap K ℂ) D) k).hom ≫
            (tateReindexTargetIso (K:=K) D k).hom) ≫ 𝟙 _
      exact (Category.comp_id _).symm)
  exact h1.postcompose (tatePeriodArrow (K:=K) D k) (filteredQuasiIso_of_isIso _)
    (tatePeriodArrow (K:=K) D k) (filteredQuasiIso_of_isIso _) (𝟙 _) (by
      change 𝟙 _ ≫ tatePeriodArrow (K:=K) D k = tatePeriodArrow (K:=K) D k ≫ 𝟙 _
      simp only [Category.id_comp,Category.comp_id])

end CodexAIGC.MixedHodge.BoundedWeightedCochain