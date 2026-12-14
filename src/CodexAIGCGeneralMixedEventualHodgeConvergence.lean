import CodexAIGCGeneralMixedStablePageHodge

noncomputable section
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

def nativeGradedCohomologyHodgeStep (a n p : ℤ) :=
    (((H.native.bifiltered.cohomologyFiltration n).step p ⊓
      (H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a).comap
        ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a).subtype).map
      (gradedClass ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a)
        ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step (a-1)))

theorem eventually_nativePage_hodge_exact (p a n : ℤ) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      ∃ e : H.native.bifiltered.toWeightedCochainComplex.SpectralPage r a n ≃ₗ[ℂ]
        (H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).Graded a,
      ((H.native.bifiltered.pageInductiveFiltration r a n).step p).map e.toLinearMap =
        H.nativeGradedCohomologyHodgeStep a n p := by
  obtain ⟨N,hN⟩ := H.native.bifiltered.toWeightedCochainComplex.eventually_stable a n
  obtain ⟨M,hM⟩ := (H.native.bifiltered.filtrationWeightedSubcomplex p).eventually_stable a n
  refine ⟨max N M,?_⟩
  intro r hr
  obtain ⟨hZ,hB⟩ := hN r (le_trans (le_max_left N M) hr)
  obtain ⟨hZp,hBp⟩ := hM r (le_trans (le_max_right N M) hr)
  exact ⟨H.native.bifiltered.toWeightedCochainComplex.pageGradedHomologyEquiv r a n hZ hB,
    H.nativeStablePage_hodge_exact p a n r hZ hB hZp hBp⟩

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex