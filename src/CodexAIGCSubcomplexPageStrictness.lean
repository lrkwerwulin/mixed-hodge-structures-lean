import CodexAIGCStrictRestriction
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

/-- Strictness on the original pages is inherited by the actual F subcomplex pages. -/
theorem filtrationSubcomplex_pageStrictness : ∀ r : ℕ,
    (∀ s ≤ r, C.PageDifferentialStrict s) → ∀ p : ℤ,
      (C.filtrationBifilteredSubcomplex p).PageDifferentialStrict r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hC p
    let S := C.filtrationBifilteredSubcomplex p
    let f := C.filtrationWeightedInclusion p
    have hCprev : ∀ s < r, C.PageDifferentialStrict s := fun s hs => hC s (le_of_lt hs)
    have hSprev : ∀ s < r, S.PageDifferentialStrict s := by
      intro s hs
      exact ih s hs (fun t ht => hC t (ht.trans (le_of_lt hs))) p
    have hmap : ∀ a n q : ℤ,
        ((S.pageInductiveFiltration r a n).step q).map (C.subcomplexPageMap p r a n)=
          (C.pageInductiveFiltration r a n).step (max p q) := by
      intro a n q
      change (((C.filtrationBifilteredSubcomplex p).pageInductiveFiltration r a n).step q).map
        (C.subcomplexPageMap p r a n)=_
      rw [← S.pageDirect_eq_inductive_of_strict r hSprev a n q,
        C.pageDirectFiltration_subcomplex_image,C.pageDirect_eq_inductive_of_strict r hCprev]
    intro a n q
    exact strict_restriction (f.spectralMap r a n) (f.spectralMap r (a-(r:ℤ)) (n+1))
      (S.toWeightedCochainComplex.spectralDifferential r a n)
      (C.toWeightedCochainComplex.spectralDifferential r a n)
      (C.subcomplexPage_injective_and_range_inductive_of_differential_strict p r hCprev (a-(r:ℤ)) (n+1)).1
      (f.spectralMap_differential r a n).symm
      ((S.pageInductiveFiltration r a n).step q)
      ((S.pageInductiveFiltration r (a-(r:ℤ)) (n+1)).step q)
      ((C.pageInductiveFiltration r a n).step p)
      ((C.pageInductiveFiltration r a n).step (max p q))
      ((C.pageInductiveFiltration r (a-(r:ℤ)) (n+1)).step p)
      ((C.pageInductiveFiltration r (a-(r:ℤ)) (n+1)).step (max p q))
      (C.subcomplexPage_injective_and_range_inductive_of_differential_strict p r hCprev a n).2
      (hmap a n q) (hmap (a-(r:ℤ)) (n+1) q)
      ((C.pageInductiveFiltration r (a-(r:ℤ)) (n+1)).antitone (le_max_left p q))
      (hC r le_rfl a n p) (hC r le_rfl a n (max p q))

end CodexAIGC.MixedHodge.BifilteredCochainComplex
