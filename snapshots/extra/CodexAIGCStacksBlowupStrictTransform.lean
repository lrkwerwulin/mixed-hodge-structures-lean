import CodexAIGCStacksBlowupClosedComparison

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/Transform/InverseImageCentre.lean
SHA-256 cb322903b9d9052580181d53bcfd53918e3afb092f1726abf0bbf263d9282b9c
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace CodexAIGC.Stacks.Blowup

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData)

/-- The complement of the pulled back exceptional divisor in the ambient base change. -/
def strictTransformOpen : (pullback f (blowUpToBase I)).Opens :=
  (pullback.snd f (blowUpToBase I)) ⁻¹ᵁ (exceptionalIdeal I).support.compl

theorem strictTransformOpen_eq_preimage :
    strictTransformOpen f I =
      (pullback.fst f (blowUpToBase I)) ⁻¹ᵁ (f ⁻¹ᵁ I.support.compl) := by
  rw [strictTransformOpen, show (exceptionalIdeal I).support.compl =
      blowUpToBase I ⁻¹ᵁ I.support.compl from (preimage_compl_support I (blowUpToBase I)).symm,
    ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.condition]

/-- The closed comparison restricts to an isomorphism off the exceptional divisor. -/
theorem isIso_blowUpComapToBaseChange_restrict :
    IsIso (blowUpComapToBaseChange f I ∣_ strictTransformOpen f I) := by
  rw [strictTransformOpen_eq_preimage]
  let b := blowUpToBase I
  let U : Y.Opens := I.support.compl
  let W : X.Opens := f ⁻¹ᵁ U
  let p := pullback.fst f b
  let c := blowUpComapToBaseChange f I
  letI : IsIso (b ∣_ U) :=
    isIso_blowUpToBase_restrict_of_subset_compl_support I U (fun _ hx => hx)
  letI : IsIso (p ∣_ W) := by
    have h := (isPullback_morphismRestrict p W).paste_vert (IsPullback.of_hasPullback f b)
    rw [← show f ∣_ U ≫ U.ι = W.ι ≫ f from morphismRestrict_ι f U] at h
    exact (h.of_bot' (isPullback_morphismRestrict b U)).isIso_fst_of_isIso
  have hcomp : IsIso ((c ≫ p) ∣_ W) := by
    rw [show c ≫ p = blowUpToBase (I.comap f) from blowUpComapToBaseChange_fst f I]
    change IsIso (blowUpToBase (I.comap f) ∣_ (f ⁻¹ᵁ I.support.compl))
    rw [preimage_compl_support]
    exact isIso_blowUpToBase_restrict_of_subset_compl_support (I.comap f) _ (fun _ hx => hx)
  rw [morphismRestrict_comp] at hcomp
  letI : IsIso ((c ∣_ p ⁻¹ᵁ W) ≫ (p ∣_ W)) := hcomp
  exact IsIso.of_isIso_comp_right (c ∣_ p ⁻¹ᵁ W) (p ∣_ W)

/-- The defining ideal of the comparison is the ideal of the schematic image of
the exceptional complement. -/
theorem ker_blowUpComapToBaseChange_eq_strictTransform :
    (blowUpComapToBaseChange f I).ker = (strictTransformOpen f I).ι.ker := by
  let V := strictTransformOpen f I
  let c := blowUpComapToBaseChange f I
  let g := blowUpToBase (I.comap f) ≫ f
  have hreg : ∀ x : blowUp (I.comap f), ∃ W : (blowUp (I.comap f)).affineOpens,
      x ∈ W.1 ∧ ∃ t ∈ nonZeroDivisors Γ(blowUp (I.comap f), W.1),
        (I.comap g).ideal W = Ideal.span {t} := by
    dsimp only [g]
    rw [Scheme.IdealSheafData.comap_comp]
    exact exceptionalIdeal_locally_regular (I.comap f)
  have hDom : IsSchemeTheoreticallyDominant ((c ⁻¹ᵁ V).ι) := by
    dsimp only [V]
    rw [strictTransformOpen_eq_preimage, ← Scheme.Hom.comp_preimage,
      show c ≫ pullback.fst _ _ = blowUpToBase (I.comap f) from blowUpComapToBaseChange_fst f I,
      ← Scheme.Hom.comp_preimage]
    exact (centreComplement_dominant_of_locallyRegular I g hreg).1
  letI : IsIso (c ∣_ V) := isIso_blowUpComapToBaseChange_restrict f I
  calc
    c.ker = ((c ⁻¹ᵁ V).ι ≫ c).ker := by
      rw [Scheme.Hom.ker_comp, hDom.ker_eq_bot, Scheme.IdealSheafData.map_bot]
    _ = V.ι.ker := by rw [← morphismRestrict_ι, Scheme.Hom.ker_comp_of_isIso]

/-- Stacks tag 080E for the relative Rees model. The blowup in the inverse image
of the centre is the schematic closure of the exceptional complement in the
ambient base change. -/
theorem nonempty_blowUpComapIsoStrictTransform :
    Nonempty (Over.mk (blowUpComapToBaseChange f I) ≅
      Over.mk (strictTransformOpen f I).ι.imageι) := by
  let c := blowUpComapToBaseChange f I
  letI : IsClosedImmersion c := isClosedImmersion_blowUpComapToBaseChange f I
  have h := ker_blowUpComapToBaseChange_eq_strictTransform f I
  have he : Over.mk c.imageι = Over.mk (strictTransformOpen f I).ι.imageι :=
    congrArg (fun J : (pullback f (blowUpToBase I)).IdealSheafData => Over.mk J.subschemeι) h
  let e : blowUp (I.comap f) ≅ c.image := asIso c.toImage
  have lift : Over.mk c ≅ Over.mk c.imageι := Over.isoMk e c.toImage_imageι
  exact ⟨lift ≪≫ eqToIso he⟩


/-- The strict transform of an admissible blowup is admissible over its source,
with the pulled back centre and the original structure morphism. -/
theorem isAdmissibleBlowup_strictTransformToSource (U : Y.Opens)
    (hI : FinitePresentation I.subschemeι)
    (hd : Disjoint (U : Set Y) (I.support : Set Y)) :
    IsAdmissibleBlowup (f ⁻¹ᵁ U)
      ((strictTransformOpen f I).ι.imageι ≫ pullback.fst f (blowUpToBase I)) := by
  let e := (Classical.choice (nonempty_blowUpComapIsoStrictTransform f I)).symm
  let e' := (Over.forget (pullback f (blowUpToBase I))).mapIso e
  have he : e'.hom ≫ blowUpComapToBaseChange f I = (strictTransformOpen f I).ι.imageι :=
    Over.w e.hom
  refine ⟨I.comap f, finitePresentation_comap_subschemeι I f hI, ?_, e', ?_⟩
  · rw [Scheme.IdealSheafData.support_comap]
    exact hd.preimage f.base
  · rw [← blowUpComapToBaseChange_fst f I, ← Category.assoc, he]

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.strictTransformOpen_eq_preimage
#print axioms CodexAIGC.Stacks.Blowup.isIso_blowUpComapToBaseChange_restrict
#print axioms CodexAIGC.Stacks.Blowup.ker_blowUpComapToBaseChange_eq_strictTransform
#print axioms CodexAIGC.Stacks.Blowup.nonempty_blowUpComapIsoStrictTransform
#print axioms CodexAIGC.Stacks.Blowup.isAdmissibleBlowup_strictTransformToSource
