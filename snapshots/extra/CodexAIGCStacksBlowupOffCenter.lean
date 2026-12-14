import CodexAIGCStacksReesUnitChart
import CodexAIGCStacksReesSheafBlowup

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/IsomorphismOffCenter/Basic.lean
SHA-256 611eb1c3eec5698378c1a6754fdc05c8b56ee9dfe7f99b16e2f70ab41d6cfec8
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace CodexAIGC.Stacks.Blowup

variable {X : Scheme.{u}}

/-- The restriction over an affine open with unit center ideal is an isomorphism. -/
private lemma isIso_blowUpToBase_restrict_affine (I : X.IdealSheafData) (U : X.affineOpens)
    (hI : I.ideal U = ⊤) : IsIso (blowUpToBase I ∣_ U.1) := by
  have chart_iso : IsIso (toSpec (I.ideal U)) := by
    rw [hI]
    exact isIso_toSpec_of_top Γ(X, U.1)
  let P := MorphismProperty.isomorphisms Scheme
  change P (blowUpToBase I ∣_ U.1)
  have hres := isPullback_morphismRestrict (blowUpToBase I) U.1
  rw [← P.cancel_left_of_respectsIso ((isPullback_blowUpChart I U).isoIsPullback _ _ hres).hom,
    (isPullback_blowUpChart I U).isoIsPullback_hom_fst _ _ hres, chartToOpen_eq]
  exact IsIso.comp_isIso' chart_iso (Iso.isIso_inv (CodexAIGC.Stacks.RelativeProj.isAffineOpen U).isoSpec)

/-- An affine open disjoint from the support of a quasi-coherent ideal sheaf is one where the
ideal is the unit ideal: the support meets the affine open in the zero locus of the ideal of
sections there, so that zero locus is empty. -/
private lemma ideal_eq_top_of_subset_compl_support (I : X.IdealSheafData) (U : X.affineOpens)
    (h : (U.1 : Set X) ⊆ (I.support : Set X)ᶜ) : I.ideal U = ⊤ := by
  have hzl : X.zeroLocus (U := U.1) (I.ideal U : Set _) ∩ (U.1 : Set X) = ∅ := by
    rw [← Scheme.IdealSheafData.coe_support_inter I U, Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz1, hz2⟩
    exact h hz2 hz1
  exact PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp (Set.image_eq_empty.mp
    ((U.2.fromSpec_image_zeroLocus (I.ideal U : Set _)).trans hzl))

/-- Being an isomorphism over an open of the target is local on that open: if a family of opens of
`W` covers it and the morphism is an isomorphism over the image in the target of each member, then
it is an isomorphism over `W`. -/
lemma isIso_morphismRestrict_of_iSup {Y Z : Scheme.{u}} (f : Y ⟶ Z) (W : Z.Opens)
    {ι : Type u} (V : ι → W.toScheme.Opens) (hV : iSup V = ⊤)
    (h : ∀ i, IsIso (f ∣_ (W.ι ''ᵁ V i))) : IsIso (f ∣_ W) := by
  have hiso : MorphismProperty.isomorphisms Scheme (f ∣_ W) := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top V hV fun i => ?_
    exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict f W (V i))).mpr (h i)
  exact hiso

/-- **The blowup morphism is an isomorphism over any open disjoint from the center.** The affine
opens of such an open cover it, and on each of them the center is the unit ideal. -/
theorem isIso_blowUpToBase_restrict_of_subset_compl_support (I : X.IdealSheafData)
    (W : X.Opens) (hW : (W : Set X) ⊆ (I.support : Set X)ᶜ) :
    IsIso (blowUpToBase I ∣_ W) := by
  refine isIso_morphismRestrict_of_iSup _ W (fun V : W.toScheme.affineOpens => V.1)
    (iSup_affineOpens_eq_top _) fun V => ?_
  have haff : IsAffineOpen (W.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion _
  exact isIso_blowUpToBase_restrict_affine I ⟨_, haff⟩
    (ideal_eq_top_of_subset_compl_support I ⟨_, haff⟩
      fun z hz => hW (Scheme.Opens.ι_image_le W V.1 hz))

/-- **Stacks Project, Tag 02OS.** The blowup of a scheme in a quasi-coherent ideal sheaf is an
isomorphism over the open complement of the closed subscheme the ideal cuts out. -/
theorem isIso_blowUp_restrict_compl_support (I : X.IdealSheafData) :
    IsIso (blowUpToBase I ∣_ (⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩ : X.Opens)) :=
  isIso_blowUpToBase_restrict_of_subset_compl_support I _ fun _ hz => hz

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.isIso_morphismRestrict_of_iSup
#print axioms CodexAIGC.Stacks.Blowup.isIso_blowUpToBase_restrict_of_subset_compl_support
#print axioms CodexAIGC.Stacks.Blowup.isIso_blowUp_restrict_compl_support
