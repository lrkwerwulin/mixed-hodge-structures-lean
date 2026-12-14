import CodexAIGCStacksStrictTransformOverOpen

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/IteratedBaseChange/Basic.lean
SHA-256 568e94bd6cd482832a128d5986a7d911ed45f64a7593b8d26dae3aff78f0ec19
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/StrictTransform/Iterated.lean
SHA-256 e9a60a75124051e543b2adf980d5a5bab63003ada449623aaa4d0e45d52ff8c9
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

namespace CodexAIGC.Stacks.Blowup

section IteratedBaseChange

variable {X S S₁ S₂ T : Scheme.{u}} (f : X ⟶ S) (b : S₁ ⟶ S)
  (c : S₂ ⟶ S₁) (d : T ⟶ S) (e : Over.mk (c ≫ b) ≅ Over.mk d)

/-- The iterated base change identified with the base change by a combined morphism. -/
def iteratedBaseChangeIso :
    pullback (pullback.snd f b) c ≅ pullback f d :=
  have : IsIso e.hom.left := (Over.forget S).map_isIso e.hom
  pullbackLeftPullbackSndIso f b c ≪≫
    asIso (pullback.map f (c ≫ b) f d (𝟙 X) e.hom.left (𝟙 S) (by simp)
      (by simpa using (Over.w e.hom).symm))

@[reassoc]
theorem iteratedBaseChangeIso_hom_fst :
    (iteratedBaseChangeIso f b c d e).hom ≫ pullback.fst f d =
      pullback.fst (pullback.snd f b) c ≫ pullback.fst f b := by
  rw [iteratedBaseChangeIso, Iso.trans_hom, asIso_hom, Category.assoc, pullback.map,
    pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]

@[reassoc]
theorem iteratedBaseChangeIso_hom_snd :
    (iteratedBaseChangeIso f b c d e).hom ≫ pullback.snd f d =
      pullback.snd (pullback.snd f b) c ≫ e.hom.left := by
  rw [iteratedBaseChangeIso, Iso.trans_hom, asIso_hom, Category.assoc, pullback.map,
    pullback.lift_snd, ← Category.assoc, pullbackLeftPullbackSndIso_hom_snd]

end IteratedBaseChange

section ExceptionalComplement

variable {X S : Scheme.{u}}

private theorem injOn_blowUpToBase_off_support (I : S.IdealSheafData) :
    Set.InjOn (blowUpToBase I).base
      ((blowUpToBase I).base ⁻¹' (I.support : Set S)ᶜ) := by
  let b := blowUpToBase I
  let V : S.Opens := I.support.compl
  letI : IsIso (b ∣_ V) :=
    isIso_blowUpToBase_restrict_of_subset_compl_support I V le_rfl
  have hinj : Function.Injective ((b ⁻¹ᵁ V).ι ≫ b).base := by
    rw [← morphismRestrict_ι, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact V.ι.isOpenEmbedding.injective.comp (b ∣_ V).isOpenEmbedding.injective
  intro x hx y hy h
  exact congrArg Subtype.val (@hinj ⟨x, hx⟩ ⟨y, hy⟩ h)

/-- The inverse image of the combined centre is the union of the first
exceptional divisor and the second centre. -/
theorem preimage_support_combined_centre (I K : S.IdealSheafData)
    (J : (blowUp I).IdealSheafData)
    (hK : (K.support : Set S) = (I.support : Set S) ∪
      (blowUpToBase I).base '' (J.support : Set (blowUp I))) :
    (blowUpToBase I).base ⁻¹' (K.support : Set S) =
      ((exceptionalIdeal I).support : Set (blowUp I)) ∪ (J.support : Set (blowUp I)) := by
  have hE : ((exceptionalIdeal I).support : Set (blowUp I)) =
      (blowUpToBase I).base ⁻¹' (I.support : Set S) :=
    congrArg (fun Z : Closeds (blowUp I) => (Z : Set (blowUp I)))
      (Scheme.IdealSheafData.support_comap I (blowUpToBase I))
  rw [hK, hE]
  ext z
  simp only [Set.mem_preimage, Set.mem_union]
  constructor
  · rintro (hz | ⟨y, hy, hyz⟩)
    · exact Or.inl hz
    · by_cases hz : blowUpToBase I z ∈ I.support
      · exact Or.inl hz
      · have hyI : blowUpToBase I y ∉ I.support := fun h => hz (hyz ▸ h)
        exact Or.inr (injOn_blowUpToBase_off_support I hyI hz hyz ▸ hy)
  · rintro (hz | hz)
    · exact Or.inl hz
    · exact Or.inr ⟨z, hz, rfl⟩

/-- The projection of the exceptional complement of a base change by a blowup
is an open immersion, by the original isomorphism away from the centre. -/
theorem isOpenImmersion_strictTransformOpen_ι_fst (f : X ⟶ S) (I : S.IdealSheafData) :
    IsOpenImmersion ((strictTransformOpen f I).ι ≫ pullback.fst f (blowUpToBase I)) := by
  let b := blowUpToBase I
  let V : S.Opens := I.support.compl
  let W := b ⁻¹ᵁ V
  letI : IsIso (b ∣_ V) :=
    isIso_blowUpToBase_restrict_of_subset_compl_support I V le_rfl
  letI : IsOpenImmersion (W.ι ≫ b) := by
    rw [← morphismRestrict_ι b V]
    infer_instance
  have hW : strictTransformOpen f I = pullback.snd f b ⁻¹ᵁ W := by
    change pullback.snd f b ⁻¹ᵁ (I.comap b).support.compl = pullback.snd f b ⁻¹ᵁ W
    rw [← preimage_compl_support I b]
  rw [hW]
  have h := (isPullback_morphismRestrict (pullback.snd f b) W).paste_vert
    (IsPullback.of_hasPullback f b).flip
  rw [← h.isoPullback_hom_snd]
  infer_instance

private theorem coe_support_exceptionalIdeal (I : S.IdealSheafData) :
    ((exceptionalIdeal I).support : Set (blowUp I)) =
      (blowUpToBase I).base ⁻¹' (I.support : Set S) :=
  congrArg (fun Z : Closeds (blowUp I) => (Z : Set (blowUp I)))
    (Scheme.IdealSheafData.support_comap I (blowUpToBase I))

private theorem opens_preimage_comp {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (Z : Set C) : (a ≫ b).base ⁻¹' Z = a.base ⁻¹' (b.base ⁻¹' Z) := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]

/-- The exceptional complement of the combined blowup pulls back to the
intersection of the complements for the two successive blowups. -/
theorem iteratedBaseChangeIso_preimage_strictTransformOpen (f : X ⟶ S)
    (I K : S.IdealSheafData) (J : (blowUp I).IdealSheafData)
    (hK : (K.support : Set S) = (I.support : Set S) ∪
      (blowUpToBase I).base '' (J.support : Set (blowUp I)))
    (e : Over.mk (blowUpToBase J ≫ blowUpToBase I) ≅ Over.mk (blowUpToBase K)) :
    (iteratedBaseChangeIso f (blowUpToBase I) (blowUpToBase J) (blowUpToBase K) e).hom ⁻¹ᵁ
        strictTransformOpen f K =
      (pullback.fst (pullback.snd f (blowUpToBase I)) (blowUpToBase J) ⁻¹ᵁ
        strictTransformOpen f I) ⊓ strictTransformOpen (pullback.snd f (blowUpToBase I)) J := by
  let b := blowUpToBase I
  let c := blowUpToBase J
  let d := blowUpToBase K
  let g := (iteratedBaseChangeIso f b c d e).hom
  let p := pullback.snd f b
  let r := pullback.snd p c
  let s := pullback.fst p c
  let q : blowUp J ⟶ blowUp K := e.hom.left
  have hg : g ≫ pullback.snd f d = r ≫ q := iteratedBaseChangeIso_hom_snd f b c d e
  have hs : s ≫ p = r ≫ c := pullback.condition
  have hq : q ≫ d = c ≫ b := Over.w e.hom
  have hE : q.base ⁻¹' ((exceptionalIdeal K).support : Set (blowUp K)) =
      c.base ⁻¹' ((exceptionalIdeal I).support : Set (blowUp I)) ∪
        ((exceptionalIdeal J).support : Set (blowUp J)) := by
    rw [coe_support_exceptionalIdeal K, coe_support_exceptionalIdeal J]
    change q.base ⁻¹' (d.base ⁻¹' (K.support : Set S)) =
      c.base ⁻¹' ((exceptionalIdeal I).support : Set (blowUp I)) ∪
        c.base ⁻¹' (J.support : Set (blowUp I))
    rw [← opens_preimage_comp, hq, opens_preimage_comp,
      preimage_support_combined_centre I K J hK, Set.preimage_union]
  have hleft : r.base ⁻¹' (c.base ⁻¹' ((exceptionalIdeal I).support : Set (blowUp I)))ᶜ =
      s.base ⁻¹' (p.base ⁻¹' ((exceptionalIdeal I).support : Set (blowUp I))ᶜ) := by
    rw [← Set.preimage_compl, ← opens_preimage_comp, ← hs, opens_preimage_comp]
  apply SetLike.coe_injective
  change g.base ⁻¹' ((pullback.snd f d).base ⁻¹'
      ((exceptionalIdeal K).support : Set (blowUp K))ᶜ) =
    (s.base ⁻¹' (p.base ⁻¹' ((exceptionalIdeal I).support : Set (blowUp I))ᶜ)) ∩
      r.base ⁻¹' ((exceptionalIdeal J).support : Set (blowUp J))ᶜ
  rw [← opens_preimage_comp, hg, opens_preimage_comp, Set.preimage_compl, hE,
    Set.compl_union, Set.preimage_inter, hleft]

end ExceptionalComplement

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.iteratedBaseChangeIso
#print axioms CodexAIGC.Stacks.Blowup.iteratedBaseChangeIso_hom_fst
#print axioms CodexAIGC.Stacks.Blowup.iteratedBaseChangeIso_hom_snd
#print axioms CodexAIGC.Stacks.Blowup.preimage_support_combined_centre
#print axioms CodexAIGC.Stacks.Blowup.isOpenImmersion_strictTransformOpen_ι_fst
#print axioms CodexAIGC.Stacks.Blowup.iteratedBaseChangeIso_preimage_strictTransformOpen
