import CodexAIGCGeneralMixedNativeDegeneration
import CodexAIGCGenericZeroPageRecursion

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

def nativePageToETwo (t : ℕ) (a n : ℤ) :
    H.native.bifiltered.toWeightedCochainComplex.SpectralPage (t+2) a n ≃ₗ[ℂ]
      H.native.bifiltered.toWeightedCochainComplex.SpectralPage 2 a n := by
  induction t with
  | zero => exact LinearEquiv.refl ℂ _
  | succ t ih =>
    have hz := H.nativeSpectralDifferentials_vanish_from_two (t+2) (by omega) a n
    exact (H.native.bifiltered.toWeightedCochainComplex.vanishingNextPageEquiv
      (t+2) a n hz.1 hz.2).trans ih

theorem nativePageToETwo_hodge (t : ℕ) (a n p : ℤ) :
    (H.native.bifiltered.pageInductiveFiltration (t+2) a n).step p =
      ((H.native.bifiltered.pageInductiveFiltration 2 a n).step p).comap
        (H.nativePageToETwo t a n).toLinearMap := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hz := H.nativeSpectralDifferentials_vanish_from_two (t+2) (by omega) a n
    have hf := H.native.bifiltered.pageInductiveFiltration_succ_of_vanishing
      (t+2) a n p hz.1 hz.2
    change (H.native.bifiltered.pageInductiveFiltration ((t+2)+1) a n).step p = _
    rw [hf,ih,← Submodule.comap_comp]
    rfl

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex