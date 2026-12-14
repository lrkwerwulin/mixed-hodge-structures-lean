import CodexAIGCNormalizedEulerE2Weights

/-! Finite E2 summation equals the actual total-cohomology Euler class. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

 theorem eTwo_class_zero_of_cohomology_outside (T : H.FiniteCohomologySupport)
    (a n : ℤ) (hn : n ∉ T.degrees) :
    MixedGrothendieckGroup.objectClass (H.eTwoMixedObject a n)=0 := by
  letI := T.outside_zero n hn
  letI : Subsingleton (MixedHodgeCat.weightGradedObject (H.cohomologyObject n) (a+n)).carrier :=
    (inferInstance : Subsingleton ((H.cohomologyMixed n).weight.Graded (a+n)))
  let e := H.eTwoTotalGradedIso a n
  letI : Subsingleton (H.eTwoMixedObject a n).carrier :=
    ⟨fun x y => MixedHodgeCat.linear_injective_of_mono e.hom (Subsingleton.elim _ _)⟩
  exact MixedGrothendieckGroup.objectClass_eq_zero_of_subsingleton _

 theorem cohomologyEulerClass_eq_eTwo_sum (S : H.FiniteEOneSupport)
    (T : H.FiniteCohomologySupport) :
    H.cohomologyEulerClass T = ∑ i ∈ S.indices, eulerSign i.2 •
      MixedGrothendieckGroup.objectClass (H.eTwoMixedObject i.1 i.2) := by
  unfold cohomologyEulerClass
  simp_rw [H.cohomology_class_sum_eTwo S, Finset.smul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hn : i.2 ∈ T.degrees
  · rw [Finset.sum_eq_single i.2]
    · simp
    · intro n hn' hne
      have hne' : i.2 ≠ n := Ne.symm hne
      simp [hne']
    · exact fun h => (h hn).elim
  · rw [H.eTwo_class_zero_of_cohomology_outside T i.1 i.2 hn]
    simp

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
