import CodexAIGCStacksBlowupOpenComparisonAffine
import CodexAIGCStacksAdmissibleBlowup
import CodexAIGCStacksNoetherianCentreExtension
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-
SPDX-License-Identifier: Apache-2.0
The final admissible extension argument is adapted from
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleExtension.lean
SHA-256 85f39086759319f817dd2315ba3b0484275f3c0221bf64a35d8d29025e81d296
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Graded TopologicalSpace

universe u

namespace CodexAIGC.Stacks.Blowup

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
  (I : Y.IdealSheafData)

private theorem reesOpenChartMap_naturality {U V : X.affineOpens} (h : U ≤ V) :
    (reesData (I.comap f)).map h ≫ blowUpOpenChartMap f I V =
      blowUpOpenChartMap f I U ≫ (reesData I).map (affineImage_mono f h) := by
  unfold blowUpOpenChartMap
  change Proj.map (reesRestrict (I.comap f) h) (reesIrrelevant_le (I.comap f) h) ≫
      Proj.map (reesOpenComparison f I V) (irrelevant_le_reesOpenComparison f I V) =
    Proj.map (reesOpenComparison f I U) (irrelevant_le_reesOpenComparison f I U) ≫
      Proj.map (reesRestrict I (affineImage_mono f h))
        (reesIrrelevant_le I (affineImage_mono f h))
  rw [← Proj.map_comp, ← Proj.map_comp]
  exact Proj.map_congr (reesOpenComparison_naturality f I h) _ _

/-- The canonical comparison from the blowup of the inverse-image ideal. -/
def blowUpOpenComparison : blowUp (I.comap f) ⟶ blowUp I :=
  colimit.desc (reesData (I.comap f)).gluingData.functor
    { pt := blowUp I
      ι :=
        { app := fun U ↦ blowUpOpenChartMap f I U ≫ blowUpChart I (affineImage f U)
          naturality := fun U V b ↦ by
            change (reesData (I.comap f)).map (leOfHom b) ≫ blowUpOpenChartMap f I V ≫
                blowUpChart I (affineImage f V) =
              (blowUpOpenChartMap f I U ≫ blowUpChart I (affineImage f U)) ≫ 𝟙 _
            rw [Category.comp_id, ← Category.assoc, reesOpenChartMap_naturality,
              Category.assoc]
            congr 1
            exact colimit.w (reesData I).gluingData.functor
              (homOfLE (affineImage_mono f (leOfHom b))) } }

@[reassoc]
theorem blowUpChart_blowUpOpenComparison (U : X.affineOpens) :
    blowUpChart (I.comap f) U ≫ blowUpOpenComparison f I =
      blowUpOpenChartMap f I U ≫ blowUpChart I (affineImage f U) :=
  colimit.ι_desc _ _

theorem blowUpOpenComparison_blowUpToBase :
    blowUpOpenComparison f I ≫ blowUpToBase I = blowUpToBase (I.comap f) ≫ f := by
  apply colimit.hom_ext
  intro U
  change blowUpChart (I.comap f) U ≫ _ = blowUpChart (I.comap f) U ≫ _
  rw [blowUpChart_blowUpOpenComparison_assoc, blowUpOpenChartMap_blowUpToBase]

private theorem exists_affineOpen_mem {S : Scheme.{u}} (x : S) :
    ∃ U : S.affineOpens, x ∈ U.1 := by
  have h : x ∈ (⨆ U : S.affineOpens, (U : S.Opens)) := by
    rw [iSup_affineOpens_eq_top]
    trivial
  exact Opens.mem_iSup.mp h

private theorem mem_blowUpChart_iff {S : Scheme.{u}} (J : S.IdealSheafData)
    (U : S.affineOpens) (x : blowUp J) :
    x ∈ (blowUpChart J U).opensRange ↔ blowUpToBase J x ∈ U.1 :=
  Iff.symm (congrArg (fun W : (blowUp J).Opens ↦ x ∈ W)
    ((reesData J).toBase_preimage_coe U)).to_iff

instance isOpenImmersion_blowUpOpenComparison : IsOpenImmersion (blowUpOpenComparison f I) := by
  apply IsOpenImmersion.of_forall_source_exists
  · intro x y hxy
    have hcomp (z : blowUp (I.comap f)) :
        blowUpToBase I (blowUpOpenComparison f I z) = f (blowUpToBase (I.comap f) z) :=
      congrArg (fun g : blowUp (I.comap f) ⟶ Y ↦ g z) (blowUpOpenComparison_blowUpToBase f I)
    have hb : blowUpToBase (I.comap f) x = blowUpToBase (I.comap f) y := f.injective
      ((hcomp x).symm.trans ((congrArg (blowUpToBase I).base hxy).trans (hcomp y)))
    obtain ⟨U, hU⟩ := exists_affineOpen_mem (blowUpToBase (I.comap f) x)
    obtain ⟨a, rfl⟩ := (mem_blowUpChart_iff (I.comap f) U x).mpr hU
    obtain ⟨b, rfl⟩ := (mem_blowUpChart_iff (I.comap f) U y).mpr (hb ▸ hU)
    apply congrArg (blowUpChart (I.comap f) U).base
    apply (blowUpOpenChartMap f I U ≫ blowUpChart I (affineImage f U)).injective
    rw [← blowUpChart_blowUpOpenComparison]
    exact hxy
  · intro x
    obtain ⟨U, hU⟩ := exists_affineOpen_mem (blowUpToBase (I.comap f) x)
    refine ⟨_, blowUpChart (I.comap f) U, inferInstance,
      (mem_blowUpChart_iff (I.comap f) U x).mpr hU, ?_⟩
    rw [blowUpChart_blowUpOpenComparison]
    infer_instance

private theorem preimage_opensRange_blowUpOpenComparison :
    blowUpToBase I ⁻¹ᵁ f.opensRange = (blowUpOpenComparison f I).opensRange := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨U, hU⟩ := exists_affineOpen_mem x
    have hy : blowUpToBase I y ∈ (affineImage f U).1 := ⟨x, hU, hx⟩
    obtain ⟨a, rfl⟩ := (mem_blowUpChart_iff I (affineImage f U) y).mpr hy
    have hh : inv (blowUpOpenChartMap f I U) ≫ blowUpChart (I.comap f) U ≫
        blowUpOpenComparison f I = blowUpChart I (affineImage f U) := by
      rw [blowUpChart_blowUpOpenComparison, IsIso.inv_hom_id_assoc]
    exact ⟨blowUpChart (I.comap f) U (inv (blowUpOpenChartMap f I U) a),
      congrArg (fun g : blowUpSpec (I.ideal (affineImage f U)) ⟶ blowUp I ↦ g a) hh⟩
  · rintro ⟨x, rfl⟩
    exact ⟨blowUpToBase (I.comap f) x, (congrArg (fun g : blowUp (I.comap f) ⟶ Y ↦ g x)
      (blowUpOpenComparison_blowUpToBase f I)).symm⟩

/-- The same relative Rees blowup commutes with base change by an open immersion. -/
theorem isPullback_blowUpOpenComparison :
    IsPullback (blowUpToBase (I.comap f)) (blowUpOpenComparison f I) f (blowUpToBase I) :=
  IsOpenImmersion.isPullback _ _ _ _ (blowUpOpenComparison_blowUpToBase f I)
    (preimage_opensRange_blowUpOpenComparison f I)

/-- Tag 080M over a locally Noetherian scheme. The restriction of the extended
admissible blowup is given by the original blowup in a pullback square. -/
theorem exists_admissibleBlowup_isPullback_of_isLocallyNoetherian
    {S V' : Scheme.{u}} [IsLocallyNoetherian S] (U V : S.Opens) [QuasiCompact V.ι]
    (b : V' ⟶ V.toScheme) (hb : IsAdmissibleBlowup (V.ι ⁻¹ᵁ U) b) :
    ∃ (S' : Scheme.{u}) (q : S' ⟶ S),
      IsAdmissibleBlowup U q ∧ ∃ g : V' ⟶ S', IsPullback b g V.ι q := by
  obtain ⟨J, _, hdisj, e, he⟩ := hb
  obtain ⟨K, hfp, hKd, hcomap⟩ :=
    exists_idealSheafData_comap_eq_of_isLocallyNoetherian U V J hdisj
  subst J
  refine ⟨blowUp K, blowUpToBase K, isAdmissibleBlowup_blowUpToBase hfp hKd, ?_⟩
  let c := blowUpOpenComparison V.ι K
  have hp := isPullback_blowUpOpenComparison V.ι K
  have hsq : CommSq b (e.hom ≫ c) V.ι (blowUpToBase K) :=
    ⟨by rw [← he, Category.assoc, Category.assoc, hp.w]⟩
  have hcan := IsPullback.of_hasPullback V.ι (blowUpToBase K)
  refine ⟨e.hom ≫ c, IsPullback.of_iso_pullback hsq
    (e ≪≫ hp.isoIsPullback _ _ hcan) ?_ ?_⟩
  · rw [Iso.trans_hom, Category.assoc, hp.isoIsPullback_hom_fst _ _ hcan, he]
  · rw [Iso.trans_hom, Category.assoc, hp.isoIsPullback_hom_snd _ _ hcan]

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.blowUpOpenComparison
#print axioms CodexAIGC.Stacks.Blowup.blowUpOpenComparison_blowUpToBase
#print axioms CodexAIGC.Stacks.Blowup.isPullback_blowUpOpenComparison
#print axioms CodexAIGC.Stacks.Blowup.exists_admissibleBlowup_isPullback_of_isLocallyNoetherian
