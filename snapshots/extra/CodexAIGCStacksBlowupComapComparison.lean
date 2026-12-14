import CodexAIGCStacksBlowupClassifyingGlobal
import CodexAIGCStacksBlowupOpenBaseChange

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

private theorem exists_blowUpComapMap :
    ∃ g : blowUp (I.comap f) ⟶ blowUp I,
      g ≫ blowUpToBase I = blowUpToBase (I.comap f) ≫ f := by
  apply ExistsUnique.exists
  apply existsUnique_hom_blowUp_of_locallyRegular
  rw [Scheme.IdealSheafData.comap_comp]
  exact exceptionalIdeal_locally_regular (I.comap f)

/-- The classifying morphism to the original blowup under arbitrary base change. -/
def blowUpComapMap : blowUp (I.comap f) ⟶ blowUp I :=
  (exists_blowUpComapMap f I).choose

@[reassoc]
theorem blowUpComapMap_toBase :
    blowUpComapMap f I ≫ blowUpToBase I = blowUpToBase (I.comap f) ≫ f :=
  (exists_blowUpComapMap f I).choose_spec

/-- The comparison with the pullback of the original blowup. -/
def blowUpComapToBaseChange : blowUp (I.comap f) ⟶ pullback f (blowUpToBase I) :=
  pullback.lift (blowUpToBase (I.comap f)) (blowUpComapMap f I)
    (blowUpComapMap_toBase f I).symm

@[reassoc]
theorem blowUpComapToBaseChange_fst :
    blowUpComapToBaseChange f I ≫ pullback.fst _ _ = blowUpToBase (I.comap f) :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem blowUpComapToBaseChange_snd :
    blowUpComapToBaseChange f I ≫ pullback.snd _ _ = blowUpComapMap f I :=
  pullback.lift_snd _ _ _

/-- The universal morphism agrees with the established comparison for open immersions. -/
theorem blowUpComapMap_eq_blowUpOpenComparison [IsOpenImmersion f] :
    blowUpComapMap f I = blowUpOpenComparison f I := by
  refine hom_blowUp_unique_of_locallyRegular I (blowUpToBase (I.comap f) ≫ f) ?_ _ _
    (blowUpComapMap_toBase f I) (blowUpOpenComparison_blowUpToBase f I)
  rw [Scheme.IdealSheafData.comap_comp]
  exact exceptionalIdeal_locally_regular (I.comap f)

/-- The chart square is cartesian with its base written as a spectrum. -/
theorem isPullback_blowUpChart_fromSpec {S : Scheme.{u}} (J : S.IdealSheafData)
    (U : S.affineOpens) :
    IsPullback (toSpec (J.ideal U)) (blowUpChart J U) U.2.fromSpec (blowUpToBase J) := by
  have h := isPullback_blowUpChart J U
  rw [chartToOpen_eq] at h
  have hIso : IsPullback (toSpec (J.ideal U)) (𝟙 _) U.2.isoSpec.inv
      (toSpec (J.ideal U) ≫ U.2.isoSpec.inv) :=
    IsPullback.of_vert_isIso ⟨(Category.id_comp _).symm⟩
  simpa only [Category.id_comp, IsAffineOpen.isoSpec_inv_ι] using hIso.paste_vert h

section Charts

variable (U : Y.affineOpens) (V : X.affineOpens) (e : V.1 ≤ f ⁻¹ᵁ U.1)

private abbrev chartBaseMap : Spec Γ(X, V.1) ⟶ Spec Γ(Y, U.1) :=
  Spec.map (f.appLE U.1 V.1 e)

private theorem isPullback_affinePullbackChart_outer :
    IsPullback (pullback.fst (chartBaseMap f U V e) (toSpec (I.ideal U)))
      (pullback.snd (chartBaseMap f U V e) (toSpec (I.ideal U)) ≫ blowUpChart I U)
      (V.2.fromSpec ≫ f) (blowUpToBase I) := by
  have h := (IsPullback.of_hasPullback (chartBaseMap f U V e) (toSpec (I.ideal U))).paste_vert
    (isPullback_blowUpChart_fromSpec I U)
  rw [show chartBaseMap f U V e ≫ U.2.fromSpec = V.2.fromSpec ≫ f from
    U.2.SpecMap_appLE_fromSpec f V.2 e] at h
  exact h

/-- An affine chart of the base change over a compatible pair of affine opens. -/
def affinePullbackChart :
    pullback (Spec.map (f.appLE U.1 V.1 e)) (toSpec (I.ideal U)) ⟶
      pullback f (blowUpToBase I) :=
  pullback.lift
    (pullback.fst (chartBaseMap f U V e) (toSpec (I.ideal U)) ≫ V.2.fromSpec)
    (pullback.snd (chartBaseMap f U V e) (toSpec (I.ideal U)) ≫ blowUpChart I U)
    (by simpa only [Category.assoc] using (isPullback_affinePullbackChart_outer f I U V e).w)

@[reassoc]
theorem affinePullbackChart_fst :
    affinePullbackChart f I U V e ≫ pullback.fst _ _ =
      pullback.fst (Spec.map (f.appLE U.1 V.1 e)) (toSpec (I.ideal U)) ≫ V.2.fromSpec :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem affinePullbackChart_snd :
    affinePullbackChart f I U V e ≫ pullback.snd _ _ =
      pullback.snd (Spec.map (f.appLE U.1 V.1 e)) (toSpec (I.ideal U)) ≫ blowUpChart I U :=
  pullback.lift_snd _ _ _

/-- The affine chart is the restriction of the pullback over the source open. -/
theorem isPullback_affinePullbackChart :
    IsPullback (affinePullbackChart f I U V e)
      (pullback.fst (Spec.map (f.appLE U.1 V.1 e)) (toSpec (I.ideal U)))
      (pullback.fst f (blowUpToBase I)) V.2.fromSpec := by
  apply IsPullback.of_right _ (affinePullbackChart_fst f I U V e)
    (IsPullback.of_hasPullback f (blowUpToBase I)).flip
  rw [affinePullbackChart_snd]
  exact (isPullback_affinePullbackChart_outer f I U V e).flip

end Charts

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.blowUpComapMap_toBase
#print axioms CodexAIGC.Stacks.Blowup.blowUpComapToBaseChange_fst
#print axioms CodexAIGC.Stacks.Blowup.blowUpComapToBaseChange_snd
#print axioms CodexAIGC.Stacks.Blowup.blowUpComapMap_eq_blowUpOpenComparison
#print axioms CodexAIGC.Stacks.Blowup.isPullback_blowUpChart_fromSpec
#print axioms CodexAIGC.Stacks.Blowup.isPullback_affinePullbackChart
