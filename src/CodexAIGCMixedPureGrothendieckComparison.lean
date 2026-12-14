import CodexAIGCFinitePureGradedRealization
import CodexAIGCMixedToPureGrothendieck

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace FinitePureGrothendieckGroup

def splitInvariant : AdditiveInvariant.{u} MixedGrothendieckGroup.{u} where
  value X := MixedGrothendieckGroup.objectClass (FinitePureGradedCat.splitObject X)
  iso e := MixedGrothendieckGroup.objectClass_iso (FinitePureGradedCat.splitFunctor.mapIso e)
  shortExact f g h := MixedGrothendieckGroup.objectClass_shortExact _ _
    (FinitePureGradedCat.splitMap_shortExact f g h)

def splitHom : FinitePureGrothendieckGroup.{u} →+ MixedGrothendieckGroup.{u} := lift splitInvariant

@[simp] theorem splitHom_objectClass (X : FinitePureGradedCat.{u}) :
    splitHom (objectClass X) = MixedGrothendieckGroup.objectClass (FinitePureGradedCat.splitObject X) :=
  lift_objectClass splitInvariant X

theorem hom_ext {A : Type*} [AddCommGroup A] (f g : FinitePureGrothendieckGroup.{u} →+ A)
    (h : ∀ X, f (objectClass X) = g (objectClass X)) : f = g := by
  have he : f.comp (QuotientAddGroup.mk' relations) = g.comp (QuotientAddGroup.mk' relations) := by
    apply FreeAbelianGroup.lift_ext
    exact h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact DFunLike.congr_fun he y

theorem graded_split_id : MixedGrothendieckGroup.gradedHom.comp splitHom =
    AddMonoidHom.id FinitePureGrothendieckGroup.{u} := by
  apply hom_ext
  intro X
  simp only [AddMonoidHom.comp_apply,splitHom_objectClass,MixedGrothendieckGroup.gradedHom_objectClass,
    AddMonoidHom.id_apply]
  exact objectClass_iso (FinitePureGradedCat.gradedRealizationIso X)

end FinitePureGrothendieckGroup
namespace MixedGrothendieckGroup

theorem weight_class_sum_of_endpoints (X : MixedHodgeCat.{u}) (a : ℤ) (N : ℕ)
    (ha : X.hodge.weight.step a = ⊥) (hb : X.hodge.weight.step (a+N) = ⊤) :
    objectClass X = ∑ j ∈ Finset.range N,
      objectClass (MixedHodgeCat.weightGradedObject X (a+(j:ℤ)+1)) := by
  have hz : Subsingleton (X.hodge.weight.step a) := by rw [ha]; infer_instance
  letI : Subsingleton (MixedHodgeCat.weightTruncationObject X a).carrier := hz
  rw [← objectClass_iso (X.weightTopIso (a+N) hb),weight_class_telescope,
    objectClass_eq_zero_of_subsingleton,zero_add]

theorem split_graded_weight_bot (X : MixedHodgeCat.{u}) (a : ℤ)
    (ha : X.hodge.weight.step a = ⊥) :
    (FinitePureGradedCat.splitObject (FinitePureGradedCat.gradedObject X)).hodge.weight.step a = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  funext k
  by_cases hk : a < k
  · exact hx k hk
  · have hd : X.hodge.weight.step k = ⊥ :=
      eq_bot_iff.mpr (by rw [← ha]; exact X.hodge.weight.monotone (by omega))
    haveI : Subsingleton (X.hodge.weight.Graded k) := by
      apply Submodule.Quotient.subsingleton_iff.mpr
      apply eq_top_iff.mpr
      intro z _
      have hz : (z : X.carrier) = 0 := by
        exact hd.le z.property
      change (z : X.carrier) ∈ X.hodge.weight.step (k-1)
      rw [hz]
      exact Submodule.zero_mem _
    change (x k : X.hodge.weight.Graded k) = 0
    exact @Subsingleton.elim (X.hodge.weight.Graded k) inferInstance (x k) 0

theorem split_graded_weight_top (X : MixedHodgeCat.{u}) (b : ℤ)
    (hb : X.hodge.weight.step b = ⊤) :
    (FinitePureGradedCat.splitObject (FinitePureGradedCat.gradedObject X)).hodge.weight.step b = ⊤ := by
  apply eq_top_iff.mpr
  intro x _ k hk
  have hd : X.hodge.weight.step (k-1) = ⊤ :=
    eq_top_iff.mpr (by rw [← hb]; exact X.hodge.weight.monotone (by omega))
  haveI : Subsingleton (X.hodge.weight.Graded k) := by
    apply Submodule.Quotient.subsingleton_iff.mpr
    apply eq_top_iff.mpr
    intro z _
    change (z : X.carrier) ∈ X.hodge.weight.step (k-1)
    rw [hd]
    trivial
  change (x k : X.hodge.weight.Graded k) = 0
  exact @Subsingleton.elim (X.hodge.weight.Graded k) inferInstance (x k) 0

def splitGradedPieceIso (X : MixedHodgeCat.{u}) (k : ℤ) :
    MixedHodgeCat.weightGradedObject (FinitePureGradedCat.splitObject (FinitePureGradedCat.gradedObject X)) k ≅
      MixedHodgeCat.weightGradedObject X k :=
  MixedHodgeCat.isoOfBijective
    (X := MixedHodgeCat.weightGradedObject (FinitePureGradedCat.splitObject (FinitePureGradedCat.gradedObject X)) k)
    (Y := MixedHodgeCat.weightGradedObject X k)
    ((FinitePureGradedCat.gradedObject X).gradedRealizationMorphism k).toMixed
    ((FinitePureGradedCat.gradedObject X).gradedPieceEquiv k).bijective

theorem split_graded_objectClass (X : MixedHodgeCat.{u}) :
    objectClass (FinitePureGradedCat.splitObject (FinitePureGradedCat.gradedObject X)) = objectClass X := by
  obtain ⟨a,b,ha,hb⟩ := X.hodge.weight.bounded
  let N := (b-a).toNat
  have hbound : b ≤ a+N := by dsimp [N]; omega
  have ht : X.hodge.weight.step (a+N) = ⊤ :=
    eq_top_iff.mpr (by rw [← hb]; exact X.hodge.weight.monotone hbound)
  rw [weight_class_sum_of_endpoints _ a N (split_graded_weight_bot X a ha)
    (split_graded_weight_top X (a+N) ht),weight_class_sum_of_endpoints X a N ha ht]
  apply Finset.sum_congr rfl
  intro j _
  exact objectClass_iso (splitGradedPieceIso X (a+(j:ℤ)+1))

theorem split_graded_id : FinitePureGrothendieckGroup.splitHom.comp gradedHom =
    AddMonoidHom.id MixedGrothendieckGroup.{u} := by
  have he : (FinitePureGrothendieckGroup.splitHom.comp gradedHom).comp
      (QuotientAddGroup.mk' relations) =
      (AddMonoidHom.id MixedGrothendieckGroup.{u}).comp (QuotientAddGroup.mk' relations) := by
    apply FreeAbelianGroup.lift_ext
    intro X
    change FinitePureGrothendieckGroup.splitHom (gradedHom (objectClass X)) = objectClass X
    rw [gradedHom_objectClass,FinitePureGrothendieckGroup.splitHom_objectClass]
    exact split_graded_objectClass X
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact DFunLike.congr_fun he y

/-- K0 equivalence with finite rational puregraded families, without a real-weight descent claim. -/
def finitePureK0Equiv : MixedGrothendieckGroup.{u} ≃+ FinitePureGrothendieckGroup.{u} where
  toFun := gradedHom
  invFun := FinitePureGrothendieckGroup.splitHom
  left_inv x := DFunLike.congr_fun split_graded_id x
  right_inv x := DFunLike.congr_fun FinitePureGrothendieckGroup.graded_split_id x
  map_add' x y := gradedHom.map_add x y

end MixedGrothendieckGroup
end CodexAIGC.MixedHodge

