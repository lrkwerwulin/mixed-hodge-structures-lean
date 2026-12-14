import CodexAIGCNormalizedEulerEOneRelations
import CodexAIGCNormalizedEulerSign

/-! Cancellation of the actual d1 images under explicit finite E1 support. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace NormalizedRationalMixedHodgeComplex

variable (H : NormalizedRationalMixedHodgeComplex.{u})

 theorem eOne_incoming_class_zero (S : H.FiniteEOneSupport) (a n : ℤ)
    (hi : (a,n) ∉ S.indices) : H.eOneIncomingBoundaryClass a n=0 := by
  letI := S.outside_zero a n hi
  exact EulerSupport.pure_image_class_zero_of_target
    (H.eOneIncomingSource a n) (H.eOnePure a n) (H.eOneIncomingMorphism a n)

 theorem eOne_outgoing_class_zero (S : H.FiniteEOneSupport) (a n : ℤ)
    (hi : (a,n) ∉ S.indices) : H.eOneOutgoingBoundaryClass a n=0 := by
  letI := S.outside_zero a n hi
  exact EulerSupport.pure_image_class_zero_of_source
    (H.eOnePure a n) (H.eOneDifferentialTarget a n) (H.eOneDifferentialMorphism a n)

 theorem eOne_boundary_sum_cancel (S : H.FiniteEOneSupport) :
    (∑ i ∈ S.indices, eulerSign i.2 • H.eOneIncomingBoundaryClass i.1 i.2) =
      -(∑ i ∈ S.indices, eulerSign i.2 • H.eOneOutgoingBoundaryClass i.1 i.2) := by
  let f : ℤ × ℤ → MixedGrothendieckGroup.{u} :=
    fun i => eulerSign i.2 • H.eOneIncomingBoundaryClass i.1 i.2
  have he := EulerSupport.sum_eq f S.indices (S.indices.map eOneNextIndex.toEmbedding)
    (by rintro ⟨a,n⟩ hi; change eulerSign n • H.eOneIncomingBoundaryClass a n=0
        rw [H.eOne_incoming_class_zero S a n hi]; simp)
    (by
      rintro ⟨a,n⟩ hi
      have hs : (a+1,n-1) ∉ S.indices := by
        intro hs
        apply hi
        apply Finset.mem_map.mpr
        refine ⟨(a+1,n-1),hs,?_⟩
        apply Prod.ext <;> dsimp [eOneNextIndex] <;> omega
      change eulerSign n • H.eOneIncomingBoundaryClass a n=0
      rw [H.eOne_boundaryClass_shift, H.eOne_outgoing_class_zero S (a+1) (n-1) hs]
      simp)
  change (∑ i ∈ S.indices, eulerSign i.2 • H.eOneIncomingBoundaryClass i.1 i.2) = _ at he
  rw [he, Finset.sum_map, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a,n⟩ hi
  change eulerSign (n+1) • H.eOneIncomingBoundaryClass (a-1) (n+1) =
    -(eulerSign n • H.eOneOutgoingBoundaryClass a n)
  have hb := H.eOne_boundaryClass_shift (a-1) (n+1)
  have hb' : H.eOneIncomingBoundaryClass (a-1) (n+1) = H.eOneOutgoingBoundaryClass a n := by
    simpa only [sub_add_cancel,add_sub_cancel_right] using hb
  rw [hb',eulerSign_add_one,neg_smul]

/-- The finite actual E1 Euler sum equals the finite actual E2 Euler sum. -/
theorem eOneEulerClass_eq_eTwo_sum (S : H.FiniteEOneSupport) :
    H.eOneEulerClass S = ∑ i ∈ S.indices, eulerSign i.2 •
      MixedGrothendieckGroup.objectClass (H.eTwoMixedObject i.1 i.2) := by
  unfold eOneEulerClass
  simp_rw [H.eOne_eTwo_local_class, smul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,H.eOne_boundary_sum_cancel S]
  abel

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge

