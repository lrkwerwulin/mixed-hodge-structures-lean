import CodexAIGCLiteralTateGradedBasisComposition

/-! Prepared, unverified: complete literal Grβ scalar augmentation square.
The inverse period lives only on the native complex side; the source basis
is a genuine K-linear map and therefore has actual real descent. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.WeightedSourceComparison
open CategoryTheory Comparison BoundedWeightedCochain
variable {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]

theorem literalTate_graded_augmentation_basis_square
    (C : BoundedWeightedCochain K) (D : BoundedNativeBifilteredCochain)
    (b : Comparison C D) (hf : (algebraMap K ℂ).Flat) (k a n : ℤ)
    (x : (ModuleCat.extendScalars (algebraMap K ℂ)).obj
      (((RationalTateTensor.bounded C k).graded a).complex.homology n)) :
    D.tateGradedCohomologyPeriodEquiv k a n
      ((graded (RationalTateTensor.bounded C k) (D.tateReindex k)
        (literalTateComparison b k) a).augmentedCohomologyMap hf n x) =
    (graded C D b (a+2*k)).augmentedCohomologyMap hf n
      ((ModuleCat.extendScalars (algebraMap K ℂ)).map
        (RationalTateTensor.gradedCohomologyBasisIso C k a n).hom x) := by
  let B := HomologicalComplex.homologyMap
    ((RationalTateTensor.boundedBasisIso C k).hom.weightGradedMap a) n
  let S := HomologicalComplex.homologyMap (C.weighted.weightReindexGradedIso (2*k) a).hom n
  let L := ModuleCat.extendScalars (algebraMap K ℂ)
  let bn := normalizedWeightShiftComparison (algebraMap K ℂ) b (2*k)
  let N := (unshiftedGradedComparison (algebraMap K ℂ) bn a).augmentedCohomologyMap hf n
  let O := (graded C D b (a+2*k)).augmentedCohomologyMap hf n
  let T := (graded (C.weightReindex (2*k)) (D.tateReindex k)
    (tateComparison b k) a).augmentedCohomologyMap hf n
  let A := (graded (RationalTateTensor.bounded C k) (D.tateReindex k)
    (literalTateComparison b k) a).augmentedCohomologyMap hf n
  let E := HomologicalComplex.homologyMap (D.bifiltered.tateReindexGradedIso k a).hom n
  have hb := gradedAugmentation_sameNative_square (D:=D.tateReindex k)
    (literalTateBasisHom b k) rfl hf a n
  change L.map B ≫ T = A at hb
  have hshift := shiftedGradedAugmentation_basis_square (algebraMap K ℂ) b hf (2*k) a n
  rw [← normalizedWeightShift_graded_augmentation_eq] at hshift
  change L.map S ≫ O = N ≫ E at hshift
  have ht := tateComparison_graded_augmentation_period b hf k a n
  change T = N ≫ HomologicalComplex.homologyMap
    ((gradedFunctor a).map (periodIso (D.toWeighted.weightReindex (2*k)) k).hom) n at ht
  have hn : A.hom x = TateComplexLattice.period k • N.hom ((L.map B).hom x) := by
    have hbX := congrArg (fun q => q.hom x) hb
    calc
      A.hom x = T.hom ((L.map B).hom x) := hbX.symm
      _ = _ := by
        rw [ht]
        exact periodIso_graded_cohomology (D.toWeighted.weightReindex (2*k)) k a n _
  change E.hom ((TatePeriodAction.equiv
    (((D.tateReindex k).nativeGraded a).complex.homology n) k).symm (A.hom x)) = _
  rw [hn]
  change E.hom (TateComplexLattice.period (-k) •
    (TateComplexLattice.period k • N.hom ((L.map B).hom x))) = _
  rw [smul_smul,TateComplexLattice.period_neg_mul,one_smul]
  have hsource : L.map (RationalTateTensor.gradedCohomologyBasisIso C k a n).hom =
      L.map B ≫ L.map S := by
    have hs := RationalTateTensor.gradedCohomologyBasisIso_hom C k a n
    change (RationalTateTensor.gradedCohomologyBasisIso C k a n).hom = B ≫ S at hs
    exact (congrArg (fun q => L.map q) hs).trans (L.map_comp B S)
  rw [hsource]
  exact (congrArg (fun q => q.hom ((L.map B).hom x)) hshift).symm

end CodexAIGC.MixedHodge.WeightedSourceComparison
