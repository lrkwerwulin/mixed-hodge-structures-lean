import CodexAIGCDeligneStableFiltrations
import CodexAIGCGradedFiltrationDifferentials
import CodexAIGCFiltrationSpectralStability
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
variable (C : FilteredRationalCochainComplex.{u})

/-- All original complexified rational page strictness transfers to the actual complex complex. -/
theorem complexified_allPageStrictness (hstrict : ∀ r : ℕ, C.PageStrictness r) :
    ∀ r : ℕ, C.toComplexBifiltered.PageDifferentialStrict r := by
  intro r
  exact (C.scalar_strictness_and_three_filtrations (r+1) (fun s _ => hstrict s)).1 r (Nat.lt_succ_self r)

/-- Total F strictness is derived, not assumed, on the original actual complexification. -/
theorem actualComplexDifferential_filtration_strict (hstrict : ∀ r : ℕ, C.PageStrictness r)
    (n p : ℤ) :
    ((C.hodge (n-1)).step p).map ((C.complex.d (n-1) n).hom.baseChange ℂ)=
      LinearMap.range ((C.complex.d (n-1) n).hom.baseChange ℂ) ⊓ (C.hodge n).step p :=
  C.toComplexBifiltered.incomingDifferential_filtration_strict_of_all_pages
    (C.complexified_allPageStrictness hstrict) n p

theorem actualFSpectralDifferential_eq_zero (hstrict : ∀ r : ℕ, C.PageStrictness r)
    (r : ℕ) (hr : 1 ≤ r) (a n : ℤ) :
    C.toComplexBifiltered.filtrationSpectralComplex.spectralDifferential r a n=0 :=
  C.toComplexBifiltered.filtrationSpectralDifferential_eq_zero_of_all_pages
    (C.complexified_allPageStrictness hstrict) r hr a n

def actualFSpectralPageEquivEOne (hstrict : ∀ r : ℕ, C.PageStrictness r) (m : ℕ) (a n : ℤ) :
    C.toComplexBifiltered.filtrationSpectralComplex.SpectralPage (m+1) a n ≃ₗ[ℂ]
      C.toComplexBifiltered.filtrationSpectralComplex.SpectralPage 1 a n :=
  C.toComplexBifiltered.filtrationSpectralPageEquivEOne (C.complexified_allPageStrictness hstrict) m a n

/-- Actual same-coefficient book 3.12(3) graded-page comparison. -/
def actualGradedFiltrationPageEquiv (hstrict : ∀ r : ℕ, C.PageStrictness r)
    (p : ℤ) (r : ℕ) (a n : ℤ) :
    GradedQuotient ((C.toComplexBifiltered.pageInductiveFiltration r a n).step p)
      ((C.toComplexBifiltered.pageInductiveFiltration r a n).step (p+1)) ≃ₗ[ℂ]
        (C.toComplexBifiltered.gradedFiltrationComplex p).SpectralPage r a n :=
  C.toComplexBifiltered.gradedFiltrationPageEquiv p r
    (fun s _ => C.complexified_allPageStrictness hstrict s) a n

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
