import CodexAIGCGeneralMixedPageInduction

noncomputable section
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem nativeSpectralDifferentials_vanish_from_two (r : ℕ) (hr : 2 ≤ r) (a n : ℤ) :
    H.native.bifiltered.toWeightedCochainComplex.spectralDifferential r a n = 0 ∧
      H.native.bifiltered.toWeightedCochainComplex.spectralIncoming r a n = 0 := by
  have hz := H.spectralDifferentials_vanish_from_two r hr a n
  have he : (r-1:ℕ)+1=r := by omega
  have hd := H.native_positive_differential_eq_zero (r-1) a n
    (by rw [he]; exact hz.1)
  have hi := H.native_positive_incoming_eq_zero (r-1) a n
    (by rw [he]; exact hz.2)
  rw [he] at hd hi
  exact ⟨hd,hi⟩

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex