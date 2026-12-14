import CodexAIGCSpectralScalarDual
import CodexAIGCHodgeDegenerationInduction
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
variable (C : FilteredRationalCochainComplex.{u})

 theorem scalar_strictness_and_three_filtrations : ∀ r : ℕ,
    (∀ s < r, C.PageStrictness s) →
    (∀ s < r, C.toComplexBifiltered.PageDifferentialStrict s) ∧
      ∀ a n p : ℤ, (C.pageDirectHodge r a n).step p=(C.pageInductiveHodge r a n).step p ∧
        (C.pageInductiveHodge r a n).step p=C.pageDualHodgeStep r a n p := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hprior
    have hraw : ∀ s < r, C.toComplexBifiltered.PageDifferentialStrict s := by
      intro s hs
      have hrec := ih s hs (fun t ht => hprior t (Nat.lt_trans ht hs))
      have hdirect : ∀ a n p : ℤ, ((C.pageDirectHodge s a n).step p).map
          ((C.spectralDifferential s a n).baseChange ℂ)=
        LinearMap.range ((C.spectralDifferential s a n).baseChange ℂ) ⊓
          (C.pageDirectHodge s (a-(s:ℤ)) (n+1)).step p := by
        intro a n p
        rw [(hrec.2 a n p).1,(hrec.2 (a-(s:ℤ)) (n+1) p).1]
        exact hprior s hs a n p
      have hrawdirect := C.complexified_differential_direct_strict s hdirect
      intro a n p
      rw [← C.toComplexBifiltered.pageDirect_eq_inductive_of_strict s hrec.1 a n p,
        ← C.toComplexBifiltered.pageDirect_eq_inductive_of_strict s hrec.1 (a-(s:ℤ)) (n+1) p]
      exact hrawdirect a n p
    refine ⟨hraw,?_⟩
    intro a n p
    have hthree := C.toComplexBifiltered.pageThreeFiltrations_eq_of_strict r hraw a n p
    have hdd := congrArg (fun P => P.map (C.complexifiedPageEquiv r a n).toLinearMap)
      (hthree.1.trans hthree.2)
    rw [C.complexifiedPageEquiv_directFiltration,C.complexifiedPageEquiv_dualFiltration] at hdd
    have heq : (C.pageDirectHodge r a n).step p=(C.pageInductiveHodge r a n).step p :=
      le_antisymm (C.pageDirectHodge_le_inductive r a n p)
        ((C.pageInductiveHodge_le_dual r a n p).trans_eq hdd.symm)
    exact ⟨heq,heq.symm.trans hdd⟩

/-- Book 3.12(1), on the original actual complexified rational pages. -/
 theorem threeFiltrationCriterion (r : ℕ) (hprior : ∀ s < r, C.PageStrictness s) :
    ∀ a n p : ℤ, (C.pageDirectHodge r a n).step p=(C.pageInductiveHodge r a n).step p ∧
      (C.pageInductiveHodge r a n).step p=C.pageDualHodgeStep r a n p :=
  (C.scalar_strictness_and_three_filtrations r hprior).2

 theorem hasDelignePageCriterion : C.HasDelignePageCriterion :=
  fun r hprior a n p => (C.threeFiltrationCriterion r hprior a n p).1

 theorem complexifiedPageEquiv_inductiveFiltration_of_strict (r : ℕ)
    (hprior : ∀ s < r, C.PageStrictness s) (a n p : ℤ) :
    ((C.toComplexBifiltered.pageInductiveFiltration r a n).step p).map
      (C.complexifiedPageEquiv r a n).toLinearMap=(C.pageInductiveHodge r a n).step p := by
  have hraw := (C.scalar_strictness_and_three_filtrations r hprior).1
  rw [← C.toComplexBifiltered.pageDirect_eq_inductive_of_strict r hraw a n p,
    C.complexifiedPageEquiv_directFiltration]
  exact (C.threeFiltrationCriterion r hprior a n p).1

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
