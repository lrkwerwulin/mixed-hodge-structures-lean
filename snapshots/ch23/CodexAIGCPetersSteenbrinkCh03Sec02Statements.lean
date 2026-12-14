import CodexAIGCDeligneGradedComparison
import CodexAIGCGradedFiltrationDifferentials
import CodexAIGCFiltrationSpectralDegeneration

/-!
# Peters–Steenbrink, Mixed Hodge Structures, §3.2: Comparison of Filtrations

Source: Chapter 3, printed pages 66–69.
Book numbers: Lemma 3.11 (parts 1–3), Theorem 3.12 (parts 1–3), (III–7).

Scope: actual cochain complexes of vector spaces over a field, with an increasing
weight filtration W and decreasing filtration F. The rational/complexified
specialization of Lemma 3.11 uses existing FilteredRationalCochainComplex.
This does not claim the book's full arbitrary-abelian-category generality.

Statement-only interface: definitions and assertions are reused verbatim from
the existing spectral-sequence development. Where a proof already exists we
reuse it instead of adding an unnecessary `sorry`. No new axioms.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_02
open CodexAIGC.MixedHodge
universe u v

section ArbitraryField
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

/-- The first direct filtration F_dir on the actual weight page E_r:
the image of E_r(F^p K,W) in E_r(K,W). -/
abbrev directFiltration (r : ℕ) (a n : ℤ) :
    DecreasingFiltration K (C.page r a n) := C.pageDirectFiltration r a n

/-- The second direct filtration F*_dir:
the kernel of E_r(K,W) → E_r(K/F^p K,W). -/
abbrev dualDirectFiltration (r : ℕ) (a n : ℤ) :
    DecreasingFiltration K (C.page r a n) := C.pageDualFiltration r a n

/-- The inductive filtration F_ind, initialized on E_0 and
transported from the cohomology of (E_r,d_r) to E_{r+1}. -/
abbrev inductiveFiltration (r : ℕ) (a n : ℤ) :
    DecreasingFiltration K (C.page r a n) := C.pageInductiveFiltration r a n

/-- Theorem 3.12(1), formula (III–7), on actual spectral-sequence pages.
The previous differentials are strict, through r₀. -/
theorem theorem_3_12_1_exact (r₀ r : ℕ)
    (hstrict : ∀ s : ℕ, s ≤ r₀ → C.PageDifferentialStrict s)
    (hr : r ≤ r₀ + 1) (p a n : ℤ) :
    Function.Injective (C.subcomplexPageMap p r a n) ∧
    LinearMap.range (C.subcomplexPageMap p r a n) =
      LinearMap.ker (C.quotientPageMap p r a n) ∧
    Function.Surjective (C.quotientPageMap p r a n) :=
  C.subcomplexPage_shortExact p r
    (by intro s hs; exact hstrict s (by omega)) a n

/-- Theorem 3.12(1), equality of the three induced filtrations
on every page up through r₀+1. -/
theorem theorem_3_12_1_agreement (r₀ r : ℕ)
    (hstrict : ∀ s : ℕ, s ≤ r₀ → C.PageDifferentialStrict s)
    (hr : r ≤ r₀ + 1) (a n p : ℤ) :
    (directFiltration C r a n).step p =
      (inductiveFiltration C r a n).step p ∧
    (inductiveFiltration C r a n).step p =
      (dualDirectFiltration C r a n).step p :=
  C.pageThreeFiltrations_eq_of_strict r
    (by intro s hs; exact hstrict s (by omega)) a n p

/-- Theorem 3.12(2): strictness on every page identifies the three
filtrations on every finite E_r. -/
theorem theorem_3_12_2_finite (hstrict : ∀ r : ℕ, C.PageDifferentialStrict r)
    (r : ℕ) (a n p : ℤ) :
    (directFiltration C r a n).step p =
      (inductiveFiltration C r a n).step p ∧
    (inductiveFiltration C r a n).step p =
      (dualDirectFiltration C r a n).step p :=
  C.pageThreeFiltrations_eq_of_strict r (fun s _ => hstrict s) a n p

/-- Theorem 3.12(3), E₁ degeneration of the spectral sequence for F:
every differential on the F-sequence from page 1 onward vanishes. -/
theorem theorem_3_12_3_F_degenerates
    (hstrict : ∀ r : ℕ, C.PageDifferentialStrict r)
    (r : ℕ) (hr : 1 ≤ r) (a n : ℤ) :
    C.filtrationSpectralComplex.spectralDifferential r a n = 0 :=
  C.filtrationSpectralDifferential_eq_zero_of_all_pages hstrict r hr a n

/-- Theorem 3.12(3), the pagewise natural comparison
Gr_F^p(E_r(K,W)) ≃ E_r(Gr_F^p K,W), for all pages. -/
def theorem_3_12_3_graded_page_equiv
    (hstrict : ∀ r : ℕ, C.PageDifferentialStrict r)
    (p : ℤ) (r : ℕ) (a n : ℤ) :
    GradedQuotient ((inductiveFiltration C r a n).step p)
      ((inductiveFiltration C r a n).step (p+1)) ≃ₗ[K]
        (C.gradedFiltrationComplex p).SpectralPage r a n :=
  C.gradedFiltrationPageEquiv p r (fun s _ => hstrict s) a n

/-- Theorem 3.12(3): the pagewise comparison intertwines d_r,
so it is a comparison of spectral-sequence differentials, not just spaces. -/
theorem theorem_3_12_3_differential_naturality
    (hstrict : ∀ r : ℕ, C.PageDifferentialStrict r)
    (p : ℤ) (r : ℕ) (a n : ℤ) :
    (C.gradedFiltrationPageEquiv p r (fun s _ => hstrict s)
      (a-(r:ℤ)) (n+1)).toLinearMap.comp
        (C.gradedInductivePageDifferential p r (hstrict r) a n) =
      ((C.gradedFiltrationComplex p).spectralDifferential r a n).comp
        (C.gradedFiltrationPageEquiv p r (fun s _ => hstrict s) a n).toLinearMap :=
  C.gradedFiltrationPageEquiv_differential p r
    (fun s _ => hstrict s) (hstrict r) a n

end ArbitraryField

section RationalAndComplex
variable (C : FilteredRationalCochainComplex.{u})

/-- Lemma 3.11(1), all three filtrations agree on E₀. -/
theorem lemma_3_11_1_E0 (a n p : ℤ) :
    (C.pageDirectHodge 0 a n).step p = (C.pageInductiveHodge 0 a n).step p ∧
    (C.pageInductiveHodge 0 a n).step p = C.pageDualHodgeStep 0 a n p :=
  C.pageThreeFiltrations_zero a n p

/-- Lemma 3.11(1), all three filtrations agree on E₁. -/
theorem lemma_3_11_1_E1 (a n p : ℤ) :
    (C.pageDirectHodge 1 a n).step p = (C.pageInductiveHodge 1 a n).step p ∧
    (C.pageInductiveHodge 1 a n).step p = C.pageDualHodgeStep 1 a n p :=
  C.pageThreeFiltrations_one a n p

/-- Lemma 3.11(2), F_dir ⊆ F_ind ⊆ F*_dir on every page E_r. -/
theorem lemma_3_11_2 (r : ℕ) (a n p : ℤ) :
    (C.pageDirectHodge r a n).step p ≤ (C.pageInductiveHodge r a n).step p ∧
    (C.pageInductiveHodge r a n).step p ≤ C.pageDualHodgeStep r a n p :=
  ⟨C.pageDirectHodge_le_inductive r a n p,
    C.pageInductiveHodge_le_dual r a n p⟩

/-- Lemma 3.11(3), comparison with the induced filtration on
Gr_W H(K) when E_r has stabilized at E∞. -/
theorem lemma_3_11_3 (r : ℕ) (a n p : ℤ)
    (hZ : C.spectralCycles r a n = C.stableCycles a n)
    (hB : C.spectralBoundaries r a n = C.stableBoundaries a n) :
    (C.pageDirectHodge r a n).step p ≤
      ((C.stableInducedHodge a n).step p).comap
        ((C.pageStabilityEquiv r a n hZ hB).baseChange ℚ ℂ _ _).toLinearMap ∧
    ((C.stableInducedHodge a n).step p).comap
        ((C.pageStabilityEquiv r a n hZ hB).baseChange ℚ ℂ _ _).toLinearMap ≤
      C.pageDualHodgeStep r a n p :=
  C.pageThreeFiltrations_stable_comparison r a n p hZ hB

/-- Theorem 3.12(2), the stable F_ind agrees with the actual
filtration on Gr_W H(K), via the canonical page/homology equivalence. -/
theorem theorem_3_12_2_stable
    (hstrict : ∀ r : ℕ, C.PageStrictness r)
    (r : ℕ) (a n p : ℤ)
    (hZ : C.spectralCycles r a n = C.stableCycles a n)
    (hB : C.spectralBoundaries r a n = C.stableBoundaries a n) :
    (C.pageInductiveHodge r a n).step p =
      ((C.cohomologyGradedHodge a n).step p).comap
        ((C.pageGradedHomologyEquiv r a n hZ hB).toLinearMap.baseChange ℂ) :=
  C.stable_inductive_eq_graded_cohomology hstrict r a n p hZ hB

end RationalAndComplex
end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_02
