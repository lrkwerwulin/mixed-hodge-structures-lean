import CodexAIGCNormalizedEulerSupportHelpers

/-! Finite actual cohomology Euler classes are invariant under actual quasi-isomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace NormalizedRationalMixedHodgeComplex

 theorem cohomologyEulerClass_invariant {H J : NormalizedRationalMixedHodgeComplex.{u}}
    (f : H ⟶ J) (hf : ∀ n, Function.Bijective (f.cohomologyLinear n))
    (S : H.FiniteCohomologySupport) (T : J.FiniteCohomologySupport) :
    H.cohomologyEulerClass S = J.cohomologyEulerClass T := by
  have hc : ∀ n, MixedGrothendieckGroup.objectClass (H.cohomologyObject n) =
      MixedGrothendieckGroup.objectClass (J.cohomologyObject n) :=
    fun n => MixedGrothendieckGroup.objectClass_iso (cohomologyIsoOfBijective f n (hf n))
  unfold cohomologyEulerClass
  simp_rw [hc]
  apply EulerSupport.sum_eq
  · intro n hn
    rw [← hc n]
    letI : Subsingleton (H.cohomologyObject n).carrier := S.outside_zero n hn
    rw [MixedGrothendieckGroup.objectClass_eq_zero_of_subsingleton]
    simp
  · intro n hn
    letI : Subsingleton (J.cohomologyObject n).carrier := T.outside_zero n hn
    rw [MixedGrothendieckGroup.objectClass_eq_zero_of_subsingleton]
    simp

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
