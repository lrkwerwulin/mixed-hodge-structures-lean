import CodexAIGCNormalizedHodgeEuler

/-! Independence of finite Euler classes from the chosen finite supports. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
namespace NormalizedRationalMixedHodgeComplex

private theorem finiteSupportSum_eq {ι A : Type*} [DecidableEq ι] [AddCommGroup A]
    (f : ι → A) (s t : Finset ι)
    (hs : ∀ i ∉ s, f i=0) (ht : ∀ i ∉ t, f i=0) :
    ∑ i ∈ s, f i = ∑ i ∈ t, f i := by
  have hsu : ∑ i ∈ s, f i = ∑ i ∈ s ∪ t, f i :=
    Finset.sum_subset Finset.subset_union_left (by intro i _ hi; exact hs i hi)
  have htu : ∑ i ∈ t, f i = ∑ i ∈ s ∪ t, f i :=
    Finset.sum_subset Finset.subset_union_right (by intro i _ hi; exact ht i hi)
  exact hsu.trans htu.symm

variable (H : NormalizedRationalMixedHodgeComplex.{u})

/-- Enlarging or changing the finite cohomology support does not change the actual Euler class. -/
theorem cohomologyEulerClass_independent (S T : H.FiniteCohomologySupport) :
    H.cohomologyEulerClass S = H.cohomologyEulerClass T := by
  apply finiteSupportSum_eq
  · intro n hn
    letI : Subsingleton (H.cohomologyObject n).carrier := S.outside_zero n hn
    rw [MixedGrothendieckGroup.objectClass_eq_zero_of_subsingleton (H.cohomologyObject n)]
    simp
  · intro n hn
    letI : Subsingleton (H.cohomologyObject n).carrier := T.outside_zero n hn
    rw [MixedGrothendieckGroup.objectClass_eq_zero_of_subsingleton (H.cohomologyObject n)]
    simp

/-- Enlarging or changing the finite E1 support does not change the actual graded Euler class. -/
theorem eOneEulerClass_independent (S T : H.FiniteEOneSupport) :
    H.eOneEulerClass S = H.eOneEulerClass T := by
  apply finiteSupportSum_eq
  · rintro ⟨a,n⟩ hn
    letI : Subsingleton (H.eOneMixedObject a n).carrier := S.outside_zero a n hn
    rw [MixedGrothendieckGroup.objectClass_eq_zero_of_subsingleton (H.eOneMixedObject a n)]
    simp
  · rintro ⟨a,n⟩ hn
    letI : Subsingleton (H.eOneMixedObject a n).carrier := T.outside_zero a n hn
    rw [MixedGrothendieckGroup.objectClass_eq_zero_of_subsingleton (H.eOneMixedObject a n)]
    simp

/-- Hodge polynomial descent commutes with the actual finite cohomology Euler sum. -/
theorem cohomologyEulerClass_hodgePolynomial (S : H.FiniteCohomologySupport) :
    MixedGrothendieckGroup.hodgePolynomialHom (H.cohomologyEulerClass S) =
      ∑ n ∈ S.degrees, eulerSign n • (H.cohomologyMixed n).hodgeEulerPolynomial := by
  simp [cohomologyEulerClass, MixedGrothendieckGroup.hodgePolynomialHom_objectClass,
    cohomologyObject]

/-- Hodge polynomial descent commutes with the actual finite E1 Euler sum. -/
theorem eOneEulerClass_hodgePolynomial (S : H.FiniteEOneSupport) :
    MixedGrothendieckGroup.hodgePolynomialHom (H.eOneEulerClass S) =
      ∑ i ∈ S.indices, eulerSign i.2 •
        ((H.eOnePure i.1 i.2).toMixed).hodgeEulerPolynomial := by
  simp [eOneEulerClass, MixedGrothendieckGroup.hodgePolynomialHom_objectClass,
    eOneMixedObject]

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge

