import CodexAIGCGeneralMixedNativeGradedCohomologyRange
import CodexAIGCGenericStablePageGradedRange

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem nativeStablePage_hodge_exact (p a n : ℤ) (r : ℕ)
    (hZ : H.native.bifiltered.toWeightedCochainComplex.spectralCycles r a n=
      H.native.bifiltered.toWeightedCochainComplex.stableCycles a n)
    (hB : H.native.bifiltered.toWeightedCochainComplex.spectralBoundaries r a n=
      H.native.bifiltered.toWeightedCochainComplex.stableBoundaries a n)
    (hZp : (H.native.bifiltered.filtrationWeightedSubcomplex p).spectralCycles r a n=
      (H.native.bifiltered.filtrationWeightedSubcomplex p).stableCycles a n)
    (hBp : (H.native.bifiltered.filtrationWeightedSubcomplex p).spectralBoundaries r a n=
      (H.native.bifiltered.filtrationWeightedSubcomplex p).stableBoundaries a n) :
    ((H.native.bifiltered.pageInductiveFiltration r a n).step p).map
      (H.native.bifiltered.toWeightedCochainComplex.pageGradedHomologyEquiv r a n hZ hB).toLinearMap =
    (((H.native.bifiltered.cohomologyFiltration n).step p ⊓
      (H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a).comap
        ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a).subtype).map
      (gradedClass ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a)
        ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step (a-1))) := by
  rw [H.nativeCohomology_graded_hodge_eq_range p n a]
  have hrange := (H.native.bifiltered.subcomplexPage_injective_and_range_inductive_of_differential_strict
    p r (fun s _ => H.nativePageDifferentialStrict_all s) a n).2
  rw [← hrange]
  exact (H.native.bifiltered.filtrationWeightedInclusion p).pageGradedHomologyEquiv_range
    r a n hZp hBp hZ hB

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex