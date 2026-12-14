import CodexAIGCDelignePageCriterion
import CodexAIGCHodgeComplexCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
variable (C : FilteredRationalCochainComplex.{u})

/-- The required criterion is now a theorem, with no extra Hodge-complex hypothesis. -/
theorem hasThreeFiltrationCriterion : C.HasThreeFiltrationCriterion := C.threeFiltrationCriterion

/-- Book 3.12(2): stable Find is the induced filtration on actual graded mathlib homology. -/
theorem stable_inductive_eq_graded_cohomology (hstrict : ∀ r : ℕ, C.PageStrictness r)
    (r : ℕ) (a n p : ℤ)
    (hZ : C.spectralCycles r a n=C.stableCycles a n)
    (hB : C.spectralBoundaries r a n=C.stableBoundaries a n) :
    (C.pageInductiveHodge r a n).step p=
      ((C.cohomologyGradedHodge a n).step p).comap
        ((C.pageGradedHomologyEquiv r a n hZ hB).toLinearMap.baseChange ℂ) := by
  have ht := C.threeFiltrationCriterion r (fun s _ => hstrict s) a n p
  have hc := C.pageThreeFiltrations_stable_comparison r a n p hZ hB
  have he : (C.pageInductiveHodge r a n).step p=
      ((C.stableInducedHodge a n).step p).comap
        ((C.pageStabilityEquiv r a n hZ hB).baseChange ℚ ℂ _ _).toLinearMap :=
    le_antisymm (ht.1.symm.le.trans hc.1) (hc.2.trans ht.2.symm.le)
  exact he.trans (C.finiteStableHodge_comap r a n p hZ hB)

/-- The threshold is degree and weight dependent, as required by biregularity. -/
theorem eventually_inductive_eq_graded_cohomology (hstrict : ∀ r : ℕ, C.PageStrictness r)
    (a n : ℤ) : ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      ∃ (hZ : C.spectralCycles r a n=C.stableCycles a n)
        (hB : C.spectralBoundaries r a n=C.stableBoundaries a n), ∀ p : ℤ,
      (C.pageInductiveHodge r a n).step p=
        ((C.cohomologyGradedHodge a n).step p).comap
          ((C.pageGradedHomologyEquiv r a n hZ hB).toLinearMap.baseChange ℂ) := by
  obtain ⟨R,hR⟩ := C.eventually_stable a n
  refine ⟨R,?_⟩
  intro r hr
  obtain ⟨hZ,hB⟩ := hR r hr
  exact ⟨hZ,hB,fun p => C.stable_inductive_eq_graded_cohomology hstrict r a n p hZ hB⟩

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
