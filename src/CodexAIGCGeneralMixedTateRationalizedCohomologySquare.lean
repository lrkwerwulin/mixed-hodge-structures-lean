import CodexAIGCLiteralTateFirstAugmentationSquare
import CodexAIGCGeneralMixedTateScalarCohomologySquare
import CodexAIGCGeneralMixedCohomologyFinite

/-! Genuine first-comparison square on original coefficient cohomology.
Prepared until verified; the original module may have torsion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory Comparison
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]

theorem literalTate_rationalizedCohomologyEquiv_square
    (H : GeneralCoefficientMixedHodgeComplex R) (k n : ℤ)
    (x : CanonicalRationalization.Carrier R ⊗[R]
      (IntegerTateTensor.bounded R k H.source).complex.homology n) :
    (RationalTateTensor.boundedBasisIso H.rationalized k).hom.cohomologyLinear n
      ((H.literalTate k).rationalizedCohomologyEquiv n x) =
    H.rationalizedCohomologyEquiv n
      ((HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso R k H.source).hom n).hom.baseChange
        (CanonicalRationalization.Carrier R) x) := by
  let K := CanonicalRationalization.Carrier R
  let B := HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso R k H.source).hom n
  let Tnew := NativeScalarExtension.tensorEquiv (S:=K)
    ((IntegerTateTensor.bounded R k H.source).complex.homology n)
  let Told := NativeScalarExtension.tensorEquiv (S:=K) (H.source.complex.homology n)
  let L := ModuleCat.extendScalars (algebraMap R K)
  let y := Tnew.symm x
  have hn := NativeScalarExtension.tensorEquiv_naturality (S:=K) B y
  change Told ((L.map B).hom y) = B.hom.baseChange K (Tnew y) at hn
  have harg : Told.symm (B.hom.baseChange K x) = (L.map B).hom y := by
    apply Told.injective
    simpa only [LinearEquiv.apply_symm_apply, y] using hn.symm
  have hs := literalTateFirstComparison_basis_square H.firstComparison
    (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R) k n
  have hx := congrArg (fun q => q.hom y) hs
  rw [(RationalTateTensor.boundedBasisIso H.rationalized k).hom.cohomologyLinear_eq_homologyMap n]
  change (HomologicalComplex.homologyMap
    (RationalTateTensor.boundedBasisIso H.rationalized k).hom.chainMap n).hom
      (((literalTateFirstComparison H.firstComparison k).augmentedCohomologyMap
        (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R) n).hom y) =
    (H.firstComparison.augmentedCohomologyMap
      (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R) n).hom
      (Told.symm (B.hom.baseChange K x))
  rw [harg]
  exact hx.symm

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex