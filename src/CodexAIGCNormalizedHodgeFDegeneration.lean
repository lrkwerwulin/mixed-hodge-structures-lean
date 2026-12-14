import CodexAIGCNormalizedMixedHodgeTheorem
import CodexAIGCDeligneGradedComparison

/-! Book 3.18 II(iv) for the actual complexification of normalized rational
mixed Hodge complexes, using the derived all-page W strictness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

theorem actualDifferential_hodge_strict (n p : ℤ) :
    ((H.filtered.hodge (n-1)).step p).map
      ((H.filtered.complex.d (n-1) n).hom.baseChange ℂ)=
    LinearMap.range ((H.filtered.complex.d (n-1) n).hom.baseChange ℂ) ⊓
      (H.filtered.hodge n).step p :=
  H.filtered.actualComplexDifferential_filtration_strict H.allPageStrictness n p

theorem fSpectralDifferential_eq_zero (r : ℕ) (hr : 1 ≤ r) (a n : ℤ) :
    H.filtered.toComplexBifiltered.filtrationSpectralComplex.spectralDifferential r a n=0 :=
  H.filtered.actualFSpectralDifferential_eq_zero H.allPageStrictness r hr a n

def fSpectralPageEquivEOne (m : ℕ) (a n : ℤ) :
    H.filtered.toComplexBifiltered.filtrationSpectralComplex.SpectralPage (m+1) a n ≃ₗ[ℂ]
      H.filtered.toComplexBifiltered.filtrationSpectralComplex.SpectralPage 1 a n :=
  H.filtered.actualFSpectralPageEquivEOne H.allPageStrictness m a n

def gradedHodgeSpectralPageEquiv (p : ℤ) (r : ℕ) (a n : ℤ) :
    GradedQuotient
      ((H.filtered.toComplexBifiltered.pageInductiveFiltration r a n).step p)
      ((H.filtered.toComplexBifiltered.pageInductiveFiltration r a n).step (p+1)) ≃ₗ[ℂ]
        (H.filtered.toComplexBifiltered.gradedFiltrationComplex p).SpectralPage r a n :=
  H.filtered.actualGradedFiltrationPageEquiv H.allPageStrictness p r a n

end CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
