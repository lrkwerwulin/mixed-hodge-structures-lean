import CodexAIGCHodgeComplexCohomology

/-! The stable-page part of Deligne's criterion for the actual rational
complex with complexified Hodge filtration. The finite-page criterion is an
explicit intermediate input; the all-page strictness assumption is the
hypothesis of book 3.12(2), rather than a degeneration conclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open Complexification

theorem stableThreeFiltrations_eq_of_strict (C : FilteredRationalCochainComplex.{u})
    (hcriterion : C.HasThreeFiltrationCriterion) (hstrict : ∀ r : ℕ, C.PageStrictness r)
    (a n p : ℤ) :
    (C.stableDirectHodge a n).step p=(C.stableInducedHodge a n).step p ∧
      (C.stableInducedHodge a n).step p=C.stableDualHodgeStep a n p := by
  obtain ⟨R,hR⟩ := C.eventually_stable a n
  obtain ⟨hZ,hB⟩ := hR R le_rfl
  have hthree := hcriterion R (fun s _ => hstrict s) a n p
  have hsame := hthree.1.trans hthree.2
  rw [C.pageDirectHodge_stability R a n p hZ hB,C.pageDualHodge_stability R a n p hZ hB] at hsame
  have he : (C.stableDirectHodge a n).step p=C.stableDualHodgeStep a n p :=
    Submodule.comap_injective_of_surjective
      ((C.pageStabilityEquiv R a n hZ hB).baseChange ℚ ℂ _ _).surjective hsame
  have hcmp := C.stableThreeFiltrations_comparison a n p
  exact ⟨le_antisymm hcmp.1 (hcmp.2.trans_eq he.symm),
    le_antisymm hcmp.2 (he.symm.le.trans hcmp.1)⟩

end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
