import CodexAIGCNormalizedEulerSupportHelpers

/-! Finite actual E2 classes recover actual cohomology classes via the weight SES. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

 theorem eTwo_subsingleton_of_eOne (a n : ℤ)
    [Subsingleton (H.filtered.SpectralPage 1 a n)] :
    Subsingleton (H.filtered.SpectralPage 2 a n) := by
  letI : Subsingleton (H.filtered.PageCohomology 1 a n) := inferInstance
  exact ⟨fun x y => (H.filtered.nextPageEquiv 1 a n).injective (Subsingleton.elim _ _)⟩

 theorem eTwo_class_zero_of_outside (S : H.FiniteEOneSupport) (a n : ℤ)
    (hi : (a,n) ∉ S.indices) :
    MixedGrothendieckGroup.objectClass (H.eTwoMixedObject a n)=0 := by
  letI := S.outside_zero a n hi
  letI : Subsingleton (H.eTwoMixedObject a n).carrier := H.eTwo_subsingleton_of_eOne a n
  exact MixedGrothendieckGroup.objectClass_eq_zero_of_subsingleton _

def eOneRowWeightSupport (S : H.FiniteEOneSupport) (n : ℤ) : Finset ℤ :=
  (S.indices.filter (fun i => i.2=n)).image (fun i => i.1+n)

 theorem totalGraded_subsingleton_outside (S : H.FiniteEOneSupport) (n k : ℤ)
    (hk : k ∉ H.eOneRowWeightSupport S n) :
    Subsingleton ((H.cohomologyMixed n).weight.Graded k) := by
  have hpair : (k-n,n) ∉ S.indices := by
    intro hi
    apply hk
    exact Finset.mem_image.mpr ⟨(k-n,n), Finset.mem_filter.mpr ⟨hi,rfl⟩,by dsimp; omega⟩
  letI := S.outside_zero (k-n) n hpair
  letI : Subsingleton (H.eTwoMixedObject (k-n) n).carrier :=
    H.eTwo_subsingleton_of_eOne (k-n) n
  have hk' : k-n+n=k := by omega
  let e := H.eTwoTotalGradedIso (k-n) n
  have hz : Subsingleton (MixedHodgeCat.weightGradedObject (H.cohomologyObject n) (k-n+n)).carrier :=
    ⟨fun x y => MixedHodgeCat.linear_injective_of_mono e.inv (Subsingleton.elim _ _)⟩
  change Subsingleton ((H.cohomologyMixed n).weight.Graded (k-n+n)) at hz
  simpa only [hk'] using hz

/-- Each actual total cohomology class is the finite sum of its E2 weight pieces. -/
theorem cohomology_class_sum_eTwo (S : H.FiniteEOneSupport) (n : ℤ) :
    MixedGrothendieckGroup.objectClass (H.cohomologyObject n) =
      ∑ i ∈ S.indices.filter (fun i => i.2=n),
        MixedGrothendieckGroup.objectClass (H.eTwoMixedObject i.1 i.2) := by
  rw [EulerSupport.weight_class_sum (H.cohomologyObject n)
    (H.eOneRowWeightSupport S n) (H.totalGraded_subsingleton_outside S n)]
  unfold eOneRowWeightSupport
  rw [Finset.sum_image (by
    intro i hi j hj hij
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    apply Prod.ext <;> dsimp at * <;> omega)]
  apply Finset.sum_congr rfl
  intro i hi
  have hn := (Finset.mem_filter.mp hi).2
  rw [← H.eTwo_objectClass i.1 n, hn]

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
