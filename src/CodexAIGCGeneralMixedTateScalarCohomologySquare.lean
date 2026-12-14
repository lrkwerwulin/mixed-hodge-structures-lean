import CodexAIGCLiteralTateTotalScalarSquare
import CodexAIGCGeneralMixedLiteralTateFactory
import CodexAIGCGeneralMixedCohomologyFiltrations
import CodexAIGCGenericScalarCohomologyNaturality

/-! The whole beta Tate square on actual tensor cohomology. Prepared until
Lean verifies this source; no filtration or final MHS compatibility is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory BoundedWeightedCochain
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]

theorem literalTate_cohomologyScalarEquiv_square
    (H : GeneralCoefficientMixedHodgeComplex R) (k n : ℤ)
    (x : ℂ ⊗[CanonicalRationalization.Carrier R]
      (RationalTateTensor.bounded H.rationalized k).weighted.complex.homology n) :
    (H.literalTate k).cohomologyScalarEquiv n x =
      TateComplexLattice.period k • H.cohomologyScalarEquiv n
        (((RationalTateTensor.boundedBasisIso H.rationalized k).hom.cohomologyLinear n).baseChange ℂ x) := by
  let Enew := scalarCohomologyTensorEquiv (RationalTateTensor.bounded H.rationalized k) n
  let Eold := scalarCohomologyTensorEquiv H.rationalized n
  let g := (RationalTateTensor.boundedBasisIso H.rationalized k).hom
  let y := Enew.symm x
  have hn := scalarCohomologyTensorEquiv_naturality g n y
  change Eold ((scalarWeightedMap g).cohomologyLinear n y) =
    (g.cohomologyLinear n).baseChange ℂ (Enew y) at hn
  have harg : Eold.symm ((g.cohomologyLinear n).baseChange ℂ x) =
      (scalarWeightedMap g).cohomologyLinear n y := by
    apply Eold.injective
    simpa only [LinearEquiv.apply_symm_apply, y] using hn.symm
  change (augmentedWeightedCohomologyMap (literalTateComparison H.secondComparison k) n).hom y =
    TateComplexLattice.period k • (augmentedWeightedCohomologyMap H.secondComparison n).hom
      (Eold.symm ((g.cohomologyLinear n).baseChange ℂ x))
  rw [harg]
  rw [(scalarWeightedMap g).cohomologyLinear_eq_homologyMap n]
  exact literalTate_total_augmentation_basis_square H.secondComparison k n y

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex