import CodexAIGCStacksBlowupStrictTransform
import CodexAIGCStacksOpenImmersionFromDenseOpen

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformIsoOverOpen.lean
SHA-256 ae3d899f76fe088ad807865e4feb958349ebb8556743acc9bf2cab55315bd3ff
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

namespace CodexAIGC.Stacks.Blowup

private theorem isIso_morphismRestrict_le {A B : Scheme.{u}} (g : A ⟶ B)
    {V W : B.Opens} (h : W ≤ V) (hg : IsIso (g ∣_ V)) : IsIso (g ∣_ W) := by
  let W' := V.ι ⁻¹ᵁ W
  have hi : V.ι ''ᵁ W' = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
  let P := MorphismProperty.isomorphisms Scheme
  have hR : P ((g ∣_ V) ∣_ W') := IsZariskiLocalAtTarget.restrict (P := P) hg W'
  have hI := (P.arrow_mk_iso_iff (morphismRestrictRestrict g V W')).mp hR
  rwa [hi] at hI

variable {X S : Scheme.{u}} (f : X ⟶ S) (I : S.IdealSheafData)

/-- The structure morphism of the strict transform, from the schematic
closure of the complement of the pulled back exceptional ideal. -/
def strictTransformToBlowUp :
    (strictTransformOpen f I).ι.image ⟶ blowUp I :=
  (strictTransformOpen f I).ι.imageι ≫ pullback.snd f (blowUpToBase I)

/-- The strict transform stays isomorphic over the inverse image of any open
on which the initial morphism is an isomorphism and the centre is absent. -/
theorem isIso_strictTransformToBlowUp_restrict (U : S.Opens) [IsIso (f ∣_ U)]
    (hU : Disjoint (U : Set S) (I.support : Set S)) :
    IsIso (strictTransformToBlowUp f I ∣_ (blowUpToBase I ⁻¹ᵁ U)) := by
  let b := blowUpToBase I
  let W : (blowUp I).Opens := b ⁻¹ᵁ U
  let p := pullback.snd f b
  let c := blowUpComapToBaseChange f I
  let s := strictTransformToBlowUp f I
  have hp : IsIso (p ∣_ W) := by
    have h := (isPullback_morphismRestrict p W).paste_vert (IsPullback.of_hasPullback f b).flip
    rw [← show b ∣_ U ≫ U.ι = W.ι ≫ b from morphismRestrict_ι b U] at h
    exact (h.of_bot' (isPullback_morphismRestrict f U)).isIso_fst_of_isIso
  have hW : p ⁻¹ᵁ W ≤ strictTransformOpen f I := by
    change p ⁻¹ᵁ W ≤ p ⁻¹ᵁ (exceptionalIdeal I).support.compl
    apply p.preimage_mono
    change W ≤ (I.comap b).support.compl
    rw [← preimage_compl_support I b]
    exact b.preimage_mono (fun _ hx hx' => (Set.disjoint_left.mp hU) hx hx')
  have hc : IsIso (c ∣_ p ⁻¹ᵁ W) :=
    isIso_morphismRestrict_le c hW (isIso_blowUpComapToBaseChange_restrict f I)
  have hcomp : IsIso ((c ≫ p) ∣_ W) := by
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hc hp

  let e := Classical.choice (nonempty_blowUpComapIsoStrictTransform f I)
  let i : blowUp (I.comap f) ≅ (strictTransformOpen f I).ι.image :=
    (Over.forget (pullback f b)).mapIso e
  have hei : i.hom ≫ (strictTransformOpen f I).ι.imageι = c := Over.w e.hom
  have hes : i.hom ≫ s = c ≫ p := by
    change i.hom ≫ (strictTransformOpen f I).ι.imageι ≫ p = _
    rw [← Category.assoc, hei]
  letI : IsIso (i.hom ∣_ s ⁻¹ᵁ W) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme)
      (f := i.hom) inferInstance _
  have hleft : IsIso ((i.hom ≫ s) ∣_ W) :=
    (congrArg (fun g : blowUp (I.comap f) ⟶ blowUp I => IsIso (g ∣_ W)) hes).mpr hcomp
  letI : IsIso ((i.hom ∣_ s ⁻¹ᵁ W) ≫ (s ∣_ W)) := by
    simpa only [morphismRestrict_comp] using hleft
  exact IsIso.of_isIso_comp_left (i.hom ∣_ s ⁻¹ᵁ W) (s ∣_ W)

/-- Once the strict transform is flat and locally of finite presentation,
a centre supported on the whole boundary gives the open immersion used in
the last step of Stacks 081S. -/
theorem isOpenImmersion_strictTransformToBlowUp_of_flat [IsSeparated f]
    [Flat (strictTransformToBlowUp f I)] [LocallyOfFinitePresentation (strictTransformToBlowUp f I)]
    (U : S.Opens) [IsIso (f ∣_ U)] (hsupp : (I.support : Set S) = (U : Set S)ᶜ) :
    IsOpenImmersion (strictTransformToBlowUp f I) := by
  let b := blowUpToBase I
  let W : (blowUp I).Opens := b ⁻¹ᵁ U
  have hU : U = I.support.compl := by
    apply SetLike.coe_injective
    simp [hsupp]
  have hW : W = (exceptionalIdeal I).support.compl :=
    (congrArg (fun V : S.Opens => b ⁻¹ᵁ V) hU).trans (preimage_compl_support I b)
  letI : IsSeparated (strictTransformToBlowUp f I) := by
    unfold strictTransformToBlowUp
    infer_instance
  letI : IsIso (strictTransformToBlowUp f I ∣_ W) :=
    isIso_strictTransformToBlowUp_restrict f I U (by rw [hsupp]; exact disjoint_compl_right)
  letI : IsAffineHom W.ι := by
    rw [hW]
    refine isAffineHom_compl_support_of_principal (exceptionalIdeal I) fun x => ?_
    obtain ⟨A, hx, a, _, ha⟩ := exceptionalIdeal_locally_regular I x
    exact ⟨A, hx, a, ha⟩
  letI : IsSchemeTheoreticallyDominant W.ι := by
    change IsSchemeTheoreticallyDominant ((b ⁻¹ᵁ U).ι)
    rw [hU]
    exact (centreComplement_dominant_of_locallyRegular I b (exceptionalIdeal_locally_regular I)).1
  exact isOpenImmersion_of_isIso_morphismRestrict (strictTransformToBlowUp f I) W

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.isIso_strictTransformToBlowUp_restrict
#print axioms CodexAIGC.Stacks.Blowup.isOpenImmersion_strictTransformToBlowUp_of_flat
