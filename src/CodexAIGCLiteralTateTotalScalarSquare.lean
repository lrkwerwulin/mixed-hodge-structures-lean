import CodexAIGCWeightedTateTotalPeriodAugmentation
import CodexAIGCLiteralTateWeightedBasisHom

/-! Prepared and unverified: whole literal beta augmentation square. The
actual K-linear tensor basis and the nonzero complex period stay distinct. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]

theorem literalTate_total_augmentation_basis_square
    {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain ℂ}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))
    (k n : ℤ)
    (x : (scalarWeightedFunctor.obj (RationalTateTensor.bounded C k)).weighted.complex.homology n) :
    (augmentedWeightedCohomologyMap (literalTateComparison b k) n).hom x =
      TateComplexLattice.period k • (augmentedWeightedCohomologyMap b n).hom
        (((weightedCohomologyFunctor n).map
          (scalarWeightedFunctor.map (RationalTateTensor.boundedBasisIso C k).hom)).hom x) := by
  have hs := augmentedWeightedCohomologyMap_square (literalTateBasisHom b k)
    (𝟙 (D.weightReindex (2*k))) rfl n
  change (weightedCohomologyFunctor n).map
    (scalarWeightedFunctor.map (RationalTateTensor.boundedBasisIso C k).hom) ≫
      augmentedWeightedCohomologyMap (tateComparison b k) n =
    augmentedWeightedCohomologyMap (literalTateComparison b k) n ≫
      (weightedCohomologyFunctor n).map (𝟙 _) at hs
  rw [CategoryTheory.Functor.map_id] at hs
  have hx := congrArg (fun q => q.hom x) hs
  change (augmentedWeightedCohomologyMap (tateComparison b k) n).hom
    (((weightedCohomologyFunctor n).map
      (scalarWeightedFunctor.map (RationalTateTensor.boundedBasisIso C k).hom)).hom x) =
    (augmentedWeightedCohomologyMap (literalTateComparison b k) n).hom x at hx
  calc
    _ = (augmentedWeightedCohomologyMap (tateComparison b k) n).hom _ := hx.symm
    _ = _ := tateComparison_total_augmentation_apply b k n _

end CodexAIGC.MixedHodge.BoundedWeightedCochain