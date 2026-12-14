import CodexAIGCNormalizedEulerE2Comparison
import CodexAIGCPureCohomologyEuler

/-! Finite-support summation helpers, proved from actual weight truncation SES. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace EulerSupport

theorem sum_eq {ι A : Type*} [DecidableEq ι] [AddCommGroup A]
    (f : ι → A) (s t : Finset ι)
    (hs : ∀ i ∉ s, f i=0) (ht : ∀ i ∉ t, f i=0) :
    ∑ i ∈ s, f i = ∑ i ∈ t, f i := by
  have hsu : ∑ i ∈ s, f i = ∑ i ∈ s ∪ t, f i :=
    Finset.sum_subset Finset.subset_union_left (by intro i _ hi; exact hs i hi)
  have htu : ∑ i ∈ t, f i = ∑ i ∈ s ∪ t, f i :=
    Finset.sum_subset Finset.subset_union_right (by intro i _ hi; exact ht i hi)
  exact hsu.trans htu.symm

/-- Any finite support for the actual graded pieces computes the original MHS class. -/
theorem weight_class_sum (X : MixedHodgeCat.{u}) (s : Finset ℤ)
    (hs : ∀ k ∉ s, Subsingleton (X.hodge.weight.Graded k)) :
    MixedGrothendieckGroup.objectClass X =
      ∑ k ∈ s, MixedGrothendieckGroup.objectClass (MixedHodgeCat.weightGradedObject X k) := by
  obtain ⟨a,b,ha,hb⟩ := X.hodge.weight.bounded
  let N := (b-a).toNat
  have ht : X.hodge.weight.step (a+N)=⊤ := eq_top_iff.mpr (by
    rw [← hb]
    apply X.hodge.weight.monotone
    dsimp [N]; omega)
  have he := MixedGrothendieckGroup.weight_class_sum_of_endpoints X a N ha ht
  let t := (Finset.range N).image (fun j : ℕ => a+j+1)
  have hsum : (∑ k ∈ t, MixedGrothendieckGroup.objectClass
      (MixedHodgeCat.weightGradedObject X k)) =
      ∑ j ∈ Finset.range N, MixedGrothendieckGroup.objectClass
        (MixedHodgeCat.weightGradedObject X (a+j+1)) := by
    dsimp [t]
    apply Finset.sum_image
    intro i _ j _ hij
    change a+(i:ℤ)+1=a+(j:ℤ)+1 at hij
    omega
  rw [← hsum] at he
  rw [he]
  apply sum_eq
  · intro k hk
    have hkout : k≤a ∨ a+N<k := by
      by_contra h
      have hkn : a<k ∧ k≤a+N := by omega
      apply hk
      apply Finset.mem_image.mpr
      refine ⟨(k-a-1).toNat, ?_, ?_⟩
      · apply Finset.mem_range.mpr; omega
      · omega
    letI : Subsingleton (MixedHodgeCat.weightGradedObject X k).carrier :=
      FinitePureGradedCat.graded_subsingleton_outside X.hodge.weight a (a+N) k ha ht hkout
    exact MixedGrothendieckGroup.objectClass_eq_zero_of_subsingleton _
  · intro k hk
    letI : Subsingleton (MixedHodgeCat.weightGradedObject X k).carrier := hs k hk
    exact MixedGrothendieckGroup.objectClass_eq_zero_of_subsingleton _

variable {A B : Type u} [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
  [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B] {k : ℤ}

theorem pure_image_class_zero_of_source (HA : PureHodgeStructure A k)
    (HB : PureHodgeStructure B k) (f : PureHodgeMorphism HA HB) [Subsingleton A] :
    MixedGrothendieckGroup.objectClass (PureEuler.object f.image)=0 := by
  letI : Subsingleton (PureEuler.object f.image).carrier := ⟨by
    intro x y
    apply Subtype.ext
    obtain ⟨a,ha⟩ := x.property
    obtain ⟨b,hb⟩ := y.property
    rw [← ha,← hb]
    exact congrArg f.linear (Subsingleton.elim a b)⟩
  exact MixedGrothendieckGroup.objectClass_eq_zero_of_subsingleton _

theorem pure_image_class_zero_of_target (HA : PureHodgeStructure A k)
    (HB : PureHodgeStructure B k) (f : PureHodgeMorphism HA HB) [Subsingleton B] :
    MixedGrothendieckGroup.objectClass (PureEuler.object f.image)=0 := by
  letI : Subsingleton (PureEuler.object f.image).carrier :=
    (inferInstance : Subsingleton (LinearMap.range f.linear))
  exact MixedGrothendieckGroup.objectClass_eq_zero_of_subsingleton _

end EulerSupport
end CodexAIGC.MixedHodge

