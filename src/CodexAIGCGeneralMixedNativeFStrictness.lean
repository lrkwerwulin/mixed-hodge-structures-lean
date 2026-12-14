import CodexAIGCGeneralMixedNativeCohomologyStrictness
import CodexAIGCDifferentialStrictness
import CodexAIGCFiltrationSpectralStability

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem nativeDifferential_hodge_strict (n p : ℤ) :
    ((H.native.bifiltered.filtration (n-1)).step p).map
      (H.native.bifiltered.complex.d (n-1) n).hom =
    LinearMap.range (H.native.bifiltered.complex.d (n-1) n).hom ⊓
      (H.native.bifiltered.filtration n).step p :=
  H.native.bifiltered.incomingDifferential_filtration_strict_of_all_pages
    H.nativePageDifferentialStrict_all n p

theorem nativeDifferentialStrict : H.native.bifiltered.DifferentialStrict := by
  intro n p
  have h := H.nativeDifferential_hodge_strict (n+1) p
  rw [show n+1-1=n by omega] at h
  exact h

theorem nativeFSpectralDifferential_eq_zero (r : ℕ) (hr : 1 ≤ r) (a n : ℤ) :
    H.native.bifiltered.filtrationSpectralComplex.spectralDifferential r a n = 0 :=
  H.native.bifiltered.filtrationSpectralDifferential_eq_zero_of_all_pages
    H.nativePageDifferentialStrict_all r hr a n

theorem nativeFSpectralIncoming_eq_zero (r : ℕ) (hr : 1 ≤ r) (a n : ℤ) :
    H.native.bifiltered.filtrationSpectralComplex.spectralIncoming r a n = 0 :=
  H.native.bifiltered.filtrationSpectralIncoming_eq_zero_of_all_pages
    H.nativePageDifferentialStrict_all r hr a n

def nativeFSpectralPageEquivEOne (t : ℕ) (a n : ℤ) :
    H.native.bifiltered.filtrationSpectralComplex.SpectralPage (t+1) a n ≃ₗ[ℂ]
      H.native.bifiltered.filtrationSpectralComplex.SpectralPage 1 a n :=
  H.native.bifiltered.filtrationSpectralPageEquivEOne H.nativePageDifferentialStrict_all t a n

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
