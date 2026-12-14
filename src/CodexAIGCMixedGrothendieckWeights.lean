import CodexAIGCMixedWeightTruncation
import CodexAIGCMixedGrothendieckGroup
import CodexAIGCMixedAbelian

/-! The finite weight-class decomposition in rational MHS K0.
This does not assert an equivalence with a separately constructed all-weight pure category. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace MixedHodgeCat

def weightBotIso (X : MixedHodgeCat.{u}) (k : ℤ) (hk : X.hodge.weight.step k = ⊥) :
    weightTruncationObject X k ≅ zeroObject.{u} := by
  have hz : Subsingleton (X.hodge.weight.step k) := by rw [hk]; infer_instance
  letI : Subsingleton (weightTruncationObject X k).carrier := hz
  exact isoOfBijective (0 : weightTruncationObject X k ⟶ zeroObject)
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun x => ⟨0,Subsingleton.elim _ _⟩⟩

theorem weight_bounded_endpoint_isos (X : MixedHodgeCat.{u}) :
    ∃ a b : ℤ, Nonempty (weightTruncationObject X a ≅ zeroObject.{u}) ∧
      Nonempty (weightTruncationObject X b ≅ X) := by
  obtain ⟨a,b,ha,hb⟩ := X.hodge.weight.bounded
  exact ⟨a,b,⟨X.weightBotIso a ha⟩,⟨X.weightTopIso b hb⟩⟩

theorem weightShortExact (X : MixedHodgeCat.{u}) (k : ℤ) :
    ShortExactData (X := weightTruncationObject X (k-1)) (Y := weightTruncationObject X k)
      (Z := weightGradedObject X k) (X.hodge.weightPredecessorInclusion k)
        (X.hodge.weightGradedProjection k) :=
  ⟨X.hodge.weight_predecessor_injective k,X.hodge.weight_sequence_exact k,
    X.hodge.weight_graded_surjective k⟩

end MixedHodgeCat
namespace MixedGrothendieckGroup

theorem objectClass_eq_zero_of_subsingleton (X : MixedHodgeCat.{u}) [Subsingleton X.carrier] :
    objectClass X = 0 := by
  have h : MixedHodgeCat.ShortExactData (𝟙 X) (𝟙 X) :=
    { injective := Function.injective_id
      exact := by
        intro x
        constructor
        · intro _; exact ⟨x,rfl⟩
        · intro _; exact Subsingleton.elim _ _
      surjective := Function.surjective_id }
  have he := objectClass_shortExact (𝟙 X) (𝟙 X) h
  exact (add_left_cancel (show objectClass X + objectClass X = objectClass X + 0 from by
    simpa only [add_zero] using he.symm))

theorem weight_step_class (X : MixedHodgeCat.{u}) (k : ℤ) :
    objectClass (MixedHodgeCat.weightTruncationObject X k) =
      objectClass (MixedHodgeCat.weightTruncationObject X (k-1)) +
        objectClass (MixedHodgeCat.weightGradedObject X k) :=
  objectClass_shortExact _ _ (X.weightShortExact k)

theorem weight_class_telescope (X : MixedHodgeCat.{u}) (a : ℤ) (N : ℕ) :
    objectClass (MixedHodgeCat.weightTruncationObject X (a+N)) =
      objectClass (MixedHodgeCat.weightTruncationObject X a) +
        ∑ j ∈ Finset.range N, objectClass (MixedHodgeCat.weightGradedObject X (a+(j:ℤ)+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [weight_step_class]
    have hi : a+(↑(N+1):ℤ)-1 = a+N := by omega
    rw [hi,ih,Finset.sum_range_succ]
    simp only [Nat.cast_add,Nat.cast_one]
    simp only [add_assoc]

theorem weight_class_finite_sum (X : MixedHodgeCat.{u}) :
    ∃ a : ℤ, ∃ N : ℕ, objectClass X =
      ∑ j ∈ Finset.range N, objectClass (MixedHodgeCat.weightGradedObject X (a+(j:ℤ)+1)) := by
  obtain ⟨a,b,ha,hb⟩ := X.hodge.weight.bounded
  let N := (b-a).toNat
  have hbound : b ≤ a+N := by dsimp [N]; omega
  have ht : X.hodge.weight.step (a+N) = ⊤ :=
    eq_top_iff.mpr (by rw [← hb]; exact X.hodge.weight.monotone hbound)
  have hz : Subsingleton (X.hodge.weight.step a) := by rw [ha]; infer_instance
  letI : Subsingleton (MixedHodgeCat.weightTruncationObject X a).carrier := hz
  refine ⟨a,N,?_⟩
  rw [← objectClass_iso (X.weightTopIso (a+N) ht),weight_class_telescope]
  rw [objectClass_eq_zero_of_subsingleton,zero_add]

end MixedGrothendieckGroup
end CodexAIGC.MixedHodge

