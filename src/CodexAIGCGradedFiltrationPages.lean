import CodexAIGCSubcomplexPageStrictness
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

theorem filtrationSubcomplex_priorStrictness (p : ℤ) (r : ℕ)
    (hprior : ∀ s < r, C.PageDifferentialStrict s) :
    ∀ s < r, (C.filtrationBifilteredSubcomplex p).PageDifferentialStrict s := by
  intro s hs
  exact C.filtrationSubcomplex_pageStrictness s (fun t ht => hprior t (Nat.lt_of_le_of_lt ht hs)) p

theorem pageInductiveFiltration_subcomplex_image_of_strict (p q : ℤ) (r : ℕ)
    (hprior : ∀ s < r, C.PageDifferentialStrict s) (a n : ℤ) :
    (((C.filtrationBifilteredSubcomplex p).pageInductiveFiltration r a n).step q).map
      (C.subcomplexPageMap p r a n)=
        (C.pageInductiveFiltration r a n).step (max p q) := by
  rw [← (C.filtrationBifilteredSubcomplex p).pageDirect_eq_inductive_of_strict r
      (C.filtrationSubcomplex_priorStrictness p r hprior),C.pageDirectFiltration_subcomplex_image,
    C.pageDirect_eq_inductive_of_strict r hprior]

def subcomplexPageEquiv (p : ℤ) (r : ℕ) (hprior : ∀ s < r, C.PageDifferentialStrict s) (a n : ℤ) :
    (C.filtrationWeightedSubcomplex p).SpectralPage r a n ≃ₗ[K]
      (C.pageInductiveFiltration r a n).step p :=
  LinearEquiv.ofBijective ((C.subcomplexPageMap p r a n).codRestrict _ (fun x => by
    rw [← (C.subcomplexPage_injective_and_range_inductive_of_differential_strict p r hprior a n).2]
    exact ⟨x,rfl⟩)) (by
      constructor
      · intro x y hxy
        exact (C.subcomplexPage_injective_and_range_inductive_of_differential_strict p r hprior a n).1
          (congrArg Subtype.val hxy)
      · intro y
        have hy : y.val ∈ LinearMap.range (C.subcomplexPageMap p r a n) :=
          (le_of_eq (C.subcomplexPage_injective_and_range_inductive_of_differential_strict p r hprior a n).2.symm) y.property
        obtain ⟨x,hx⟩ := hy
        exact ⟨x,Subtype.ext hx⟩)

theorem subcomplexPageEquiv_denominator (p : ℤ) (r : ℕ)
    (hprior : ∀ s < r, C.PageDifferentialStrict s) (a n : ℤ) :
    (((C.filtrationBifilteredSubcomplex p).pageInductiveFiltration r a n).step (p+1)).map
      (C.subcomplexPageEquiv p r hprior a n).toLinearMap=
        relativeSubspace ((C.pageInductiveFiltration r a n).step p)
          ((C.pageInductiveFiltration r a n).step (p+1)) := by
  apply Submodule.map_injective_of_injective ((C.pageInductiveFiltration r a n).step p).injective_subtype
  rw [← Submodule.map_comp]
  change (((C.filtrationBifilteredSubcomplex p).pageInductiveFiltration r a n).step (p+1)).map
    (C.subcomplexPageMap p r a n)=
      (((C.pageInductiveFiltration r a n).step (p+1)).comap
        ((C.pageInductiveFiltration r a n).step p).subtype).map
          ((C.pageInductiveFiltration r a n).step p).subtype
  rw [C.pageInductiveFiltration_subcomplex_image_of_strict p (p+1) r hprior a n,Submodule.map_comap_subtype]
  rw [max_eq_right (show p ≤ p+1 by omega)]
  exact (inf_eq_right.mpr ((C.pageInductiveFiltration r a n).antitone (by omega))).symm

/-- Canonical book 3.12(3) page comparison, built from actual subcomplexes and quotients. -/
def gradedFiltrationPageEquiv (p : ℤ) (r : ℕ)
    (hprior : ∀ s < r, C.PageDifferentialStrict s) (a n : ℤ) :
    GradedQuotient ((C.pageInductiveFiltration r a n).step p)
      ((C.pageInductiveFiltration r a n).step (p+1)) ≃ₗ[K]
        (C.gradedFiltrationComplex p).SpectralPage r a n :=
  (Submodule.Quotient.equiv
    (((C.filtrationBifilteredSubcomplex p).pageInductiveFiltration r a n).step (p+1))
    (relativeSubspace ((C.pageInductiveFiltration r a n).step p)
      ((C.pageInductiveFiltration r a n).step (p+1)))
    (C.subcomplexPageEquiv p r hprior a n)
    (C.subcomplexPageEquiv_denominator p r hprior a n)).symm.trans
    ((LinearEquiv.cast (R := K)
      (M := fun Q : Submodule K ((C.filtrationWeightedSubcomplex p).SpectralPage r a n) =>
        (C.filtrationWeightedSubcomplex p).SpectralPage r a n ⧸ Q)
      (show ((C.filtrationBifilteredSubcomplex p).pageInductiveFiltration r a n).step (p+1)=
        LinearMap.ker (C.gradedFiltrationPageProjection p r a n) from
        ((C.filtrationBifilteredSubcomplex p).subcomplexPage_injective_and_range_inductive_of_differential_strict
          (p+1) r (C.filtrationSubcomplex_priorStrictness p r hprior) a n).2.symm.trans
        ((C.filtrationBifilteredSubcomplex p).subcomplexPage_shortExact (p+1) r
          (C.filtrationSubcomplex_priorStrictness p r hprior) a n).2.1)).trans
      ((C.gradedFiltrationPageProjection p r a n).quotKerEquivOfSurjective
        ((C.filtrationBifilteredSubcomplex p).subcomplexPage_shortExact (p+1) r
          (C.filtrationSubcomplex_priorStrictness p r hprior) a n).2.2))

end CodexAIGC.MixedHodge.BifilteredCochainComplex
