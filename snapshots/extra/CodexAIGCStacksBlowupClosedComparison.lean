import CodexAIGCStacksAffineBlowupClosedBaseChange
import CodexAIGCStacksBlowupComapComparison
import CodexAIGCStacksIdealSheafComapMul

/-!
# The closed comparison with the base changed blowup

On compatible affine opens, the actual comparison is the closed immersion
induced by the quotient of the tensor product Rees algebra. The cartesian
chart squares identify these affine closed immersions with the restrictions
of the global comparison.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open CodexAIGC.Stacks.IdealSheaf

universe u

namespace CodexAIGC.Stacks.Blowup

private theorem exists_affineComparison {R : Type u} (T : Type u) [CommRing R] [CommRing T]
    [Algebra R T] (I : Ideal R) (K : Ideal T) (hK : K = I.map (algebraMap R T)) :
    ∃ q : blowUpSpec K ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R T))) (toSpec I),
      IsClosedImmersion q ∧ q ≫ pullback.fst _ _ = toSpec K := by
  subst K
  exact ⟨affineBlowupToBaseChange T I, isClosedImmersion_affineBlowupToBaseChange T I,
    affineBlowupToBaseChange_fst T I⟩

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)
  (U : Y.affineOpens) (V : X.affineOpens) (e : V.1 ≤ f ⁻¹ᵁ U.1)

/-- The canonical comparison on compatible affine charts gives a cartesian
restriction whose vertical comparison is a closed immersion. -/
theorem exists_isPullback_affineClosedComparison :
    ∃ q : blowUpSpec ((I.comap f).ideal V) ⟶
        pullback (Spec.map (f.appLE U.1 V.1 e)) (toSpec (I.ideal U)),
      IsClosedImmersion q ∧ IsPullback (blowUpChart (I.comap f) V)
        q (blowUpComapToBaseChange f I) (affinePullbackChart f I U V e) := by
  let J := I.comap f
  let b := blowUpToBase I
  let a := blowUpChart J V
  let c := blowUpComapToBaseChange f I
  let j := affinePullbackChart f I U V e
  letI : Algebra Γ(Y, U.1) Γ(X, V.1) := (f.appLE U.1 V.1 e).hom.toAlgebra
  have hK : J.ideal V = (I.ideal U).map (algebraMap Γ(Y, U.1) Γ(X, V.1)) :=
    ideal_comap_appLE I f U V e
  obtain ⟨q, hq, hqfst⟩ := exists_affineComparison Γ(X, V.1) (I.ideal U) (J.ideal V) hK
  change q ≫ pullback.fst (Spec.map (f.appLE U.1 V.1 e)) (toSpec (I.ideal U)) = _ at hqfst
  have hsource := isPullback_blowUpChart_fromSpec J V
  have htarget := isPullback_affinePullbackChart f I U V e
  have hCF : c ≫ pullback.fst f b = blowUpToBase J := blowUpComapToBaseChange_fst f I
  have hJF : j ≫ pullback.fst f b =
      pullback.fst (Spec.map (f.appLE U.1 V.1 e)) (toSpec (I.ideal U)) ≫ V.2.fromSpec :=
    affinePullbackChart_fst f I U V e
  have hfst : (a ≫ c) ≫ pullback.fst f b = (q ≫ j) ≫ pullback.fst f b := by
    calc
      _ = a ≫ blowUpToBase J := by rw [Category.assoc, hCF]
      _ = toSpec (J.ideal V) ≫ V.2.fromSpec := hsource.w.symm
      _ = _ := by rw [Category.assoc, hJF, ← Category.assoc q, hqfst]
  let g := blowUpToBase J ≫ f
  have hreg : ∀ x : blowUp J, ∃ W : (blowUp J).affineOpens, x ∈ W.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(blowUp J, W.1), (I.comap g).ideal W = Ideal.span {t} := by
    dsimp only [g]
    rw [Scheme.IdealSheafData.comap_comp]
    exact exceptionalIdeal_locally_regular J
  have hdense := (centreComplement_dominant_of_locallyRegular I g hreg).2 _ a inferInstance
  letI : IsIso (b ∣_ I.support.compl) :=
    isIso_blowUpToBase_restrict_of_subset_compl_support I I.support.compl (fun _ hx => hx)
  have hsnd : (a ≫ c) ≫ pullback.snd f b = (q ≫ j) ≫ pullback.snd f b := by
    refine eq_of_comp_eq b (V := I.support.compl) (f := a ≫ g) hdense _ _ ?_ ?_
    · simp only [c, g, b, J, Category.assoc, blowUpComapToBaseChange_snd, blowUpComapMap_toBase]
    · calc
        _ = ((q ≫ j) ≫ pullback.fst f b) ≫ f := by
          simp only [Category.assoc, pullback.condition]
        _ = (a ≫ blowUpToBase J) ≫ f := by
          rw [← hfst, Category.assoc a c (pullback.fst f b), hCF]
        _ = a ≫ g := Category.assoc _ _ _
  have hcomm : a ≫ c = q ≫ j := pullback.hom_ext hfst hsnd
  have hcomp : IsPullback a
      (q ≫ pullback.fst (Spec.map (f.appLE U.1 V.1 e)) (toSpec (I.ideal U)))
      (c ≫ pullback.fst f b) V.2.fromSpec := by
    rw [hqfst, hCF]
    exact hsource.flip
  exact ⟨q, hq, IsPullback.of_bot hcomp hcomm htarget⟩

/-- For an arbitrary morphism, the blowup of the inverse image of the centre
is a closed subscheme of the base change of the original blowup. -/
theorem isClosedImmersion_blowUpComapToBaseChange :
    IsClosedImmersion (blowUpComapToBaseChange f I) := by
  let p := pullback.fst f (blowUpToBase I)
  let c := blowUpComapToBaseChange f I
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsClosedImmersion) ?_
  intro x
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f (p x)))
  obtain ⟨V, hV, hxV, e⟩ := exists_isAffineOpen_mem_and_subset
    (show p x ∈ f ⁻¹ᵁ U from hxU)
  let j := affinePullbackChart f I ⟨U, hU⟩ ⟨V, hV⟩ e
  have hj := isPullback_affinePullbackChart f I ⟨U, hU⟩ ⟨V, hV⟩ e
  letI : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hj.flip inferInstance
  have hRange : j.opensRange = p ⁻¹ᵁ V := by
    rw [Proj.opensRange_eq_preimage_of_isPullback hj.flip, hV.opensRange_fromSpec]
  refine ⟨j.opensRange, hRange.symm ▸ hxV, ?_⟩
  obtain ⟨q, hq, hcart⟩ := exists_isPullback_affineClosedComparison f I ⟨U, hU⟩ ⟨V, hV⟩ e
  apply (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion (morphismRestrictOpensRange c j)).mpr
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) hcart.isoPullback.hom,
    hcart.isoPullback_hom_snd]
  exact hq

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.exists_isPullback_affineClosedComparison
#print axioms CodexAIGC.Stacks.Blowup.isClosedImmersion_blowUpComapToBaseChange
