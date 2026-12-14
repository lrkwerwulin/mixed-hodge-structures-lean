import CodexAIGCGradedFiltrationComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

theorem pageDirectFiltration_subcomplex_image (p q : ℤ) (r : ℕ) (a n : ℤ) :
    (((C.filtrationBifilteredSubcomplex p).pageDirectFiltration r a n).step q).map
      (C.subcomplexPageMap p r a n)=
        (C.pageDirectFiltration r a n).step (max p q) := by
  apply le_antisymm
  · rintro y ⟨x,⟨v,hv,rfl⟩,rfl⟩
    refine ⟨⟨v.val.val,?_⟩,?_,rfl⟩
    · exact v.property
    · change v.val.val ∈ (C.filtration n).step (max p q)
      by_cases hpq : p ≤ q
      · rw [max_eq_right hpq]
        exact hv
      · rw [max_eq_left (le_of_not_ge hpq)]
        exact v.val.property
  · rintro y ⟨z,hz,rfl⟩
    have hzp : z.val ∈ (C.filtration n).step p :=
      (C.filtration n).antitone (le_max_left p q) hz
    have hzq : z.val ∈ (C.filtration n).step q :=
      (C.filtration n).antitone (le_max_right p q) hz
    let v : (C.filtrationWeightedSubcomplex p).spectralCycles r a n := ⟨⟨z.val,hzp⟩,z.property⟩
    exact ⟨gradedClass _ _ v,⟨v,hzq,rfl⟩,rfl⟩

end CodexAIGC.MixedHodge.BifilteredCochainComplex
