import CodexAIGCSec02ResidueWeightSheafSections
import CodexAIGCSec02OrdinaryResidueSections

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace CodexAIGC.Sec02ResidueWeightEvaluation

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open MixedHodge.NativeSheafFilteredComplexData Sec02ResidueWeightSheafSections
open Sec02PointwiseResidueRestriction

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
variable (I : Finset (Fin D.count)) (q : ℕ)

private abbrev Y := (intersectionModel D I).analytic
private abbrev E := (intersectionBoundary D I).divisor
private abbrev G := (ordinaryResidueTarget D I).X ((I.card + q : ℕ) : ℤ)

def ordinaryEntry (V : Opens X.space) (b : HolomorphicForm (Y D I) (stratumOpen D I V) q) :
    (G D I q).obj.obj (op V) :=
  ((ordinaryResidueTargetTermIso D I q).inv.hom.app (op V)).hom
    (((holomorphicSectionUnit (Y D I) q).app (op (stratumOpen D I V))).hom b)

theorem ordinaryEntry_surjective (V : Opens X.space) :
    Function.Surjective (ordinaryEntry D I q V) := by
  letI : IsIso (holomorphicSectionUnit (Y D I) q) := HolomorphicPushPull.unit_isIso (Y D I) q
  let e := ordinaryResidueTargetTermIso D I q
  exact ((ConcreteCategory.bijective_of_isIso (e.inv.hom.app (op V))).comp
    (ConcreteCategory.bijective_of_isIso ((holomorphicSectionUnit (Y D I) q).app
      (op (stratumOpen D I V))))).2

theorem ordinaryEntry_restrict {U V : Opens X.space} (h : U ≤ V)
    (b : HolomorphicForm (Y D I) (stratumOpen D I V) q) :
    (((G D I q).obj.map (homOfLE h).op)).hom (ordinaryEntry D I q V b) =
      ordinaryEntry D I q U (formRestrict (Y D I) (stratumRestriction D I h) q b) := by
  let e := (ordinaryResidueTargetTermIso D I q).inv.hom
  let t := holomorphicSectionUnit (Y D I) q
  let j := (homOfLE h).op
  let k := (homOfLE (stratumRestriction D I h)).op
  let s := (t.app (op (stratumOpen D I V))).hom b
  have hn := congrArg (fun m => m.hom s) (e.naturality j)
  have ht := congrArg (fun m => m.hom b) (t.naturality k).symm
  change (((holomorphicFormSheaf (Y D I) q).obj.map k).hom s) =
    (t.app (op (stratumOpen D I U))).hom (formRestrict (Y D I) (stratumRestriction D I h) q b) at ht
  exact hn.symm.trans (congrArg (fun u => (e.app (op U)).hom u) ht)

theorem ordinaryEntry_zero (V : Opens X.space) : ordinaryEntry D I q V 0 = 0 := by
  unfold ordinaryEntry
  rw [map_zero, map_zero]

private def inclusionTerm : G D I q ⟶
    (TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map).obj
      (logarithmicFormSheaf (E D I) q) :=
  (ordinaryResidueInclusion D I).f ((I.card + q : ℕ) : ℤ) ≫ (residueTargetTermIso D I q).hom

theorem entry_residue {m : ℤ} (c : Cover D (I.card + q) m) (hc : CoverLaw D c)
    (r : (logWeightSubcomplex D m : Complex ℂ X.space) ⟶ ordinaryResidueTarget D I)
    (hr : r ≫ ordinaryResidueInclusion D I = (logWeightSubcomplex D m).arrow ≫ residueMap D I)
    (V : Opens X.space) (a : logWeightSubmodule D V (I.card + q) m) :
    (((r.f ((I.card + q : ℕ) : ℤ) ≫ inclusionTerm D I q).hom.app (op V))).hom (entry D c V a) =
      (((logSectionUnit (E D I) q).app (op (stratumOpen D I V))).hom)
        (residueSections D I q V a.val) := by
  let p := I.card + q
  have hh := congrArg (fun f => f.f (p : ℤ)) hr
  simp only [HomologicalComplex.comp_f] at hh
  have he : r.f (p : ℤ) ≫ inclusionTerm D I q =
      (logWeightSubcomplex D m).arrow.f (p : ℤ) ≫
        (residueMap D I).f (p : ℤ) ≫ (residueTargetTermIso D I q).hom := by
    rw [inclusionTerm, ← Category.assoc, hh, Category.assoc]
  rw [he]
  let f := (residueMap D I).f (p : ℤ) ≫ (residueTargetTermIso D I q).hom
  change (f.hom.app (op V)).hom
    ((((logWeightSubcomplex D m).arrow.f (p : ℤ)).hom.app (op V)).hom (entry D c V a)) = _
  rw [entry_image D c hc V a]
  exact residueMap_local_formula D I q V a.val

theorem raw_residue_zero {m : ℤ} (c : Cover D (I.card + q) m) (hc : CoverLaw D c)
    (r : (logWeightSubcomplex D m : Complex ℂ X.space) ⟶ ordinaryResidueTarget D I)
    (hr : r ≫ ordinaryResidueInclusion D I = (logWeightSubcomplex D m).arrow ≫ residueMap D I)
    (V : Opens X.space) (a : logWeightSubmodule D V (I.card + q) m)
    (ha : ((r.f ((I.card + q : ℕ) : ℤ)).hom.app (op V)).hom (entry D c V a) = 0) :
    residueSections D I q V a.val = 0 := by
  letI : IsIso (logSectionUnit (E D I) q) := logSectionUnit_isIso (E D I) q
  letI : IsIso ((logSectionUnit (E D I) q).app (op (stratumOpen D I V))) :=
    NatIso.isIso_app_of_isIso (logSectionUnit (E D I) q) (op (stratumOpen D I V))
  apply (ConcreteCategory.bijective_of_isIso
    ((logSectionUnit (E D I) q).app (op (stratumOpen D I V)))).1
  have h := entry_residue D I q c hc r hr V a
  change ((inclusionTerm D I q).hom.app (op V)).hom
    (((r.f ((I.card + q : ℕ) : ℤ)).hom.app (op V)).hom (entry D c V a)) = _ at h
  rw [ha, map_zero] at h
  rw [map_zero]
  exact h.symm

/-- A formula for the weighted section determines its ordinary residue
through the original inclusion of ordinary forms. -/
theorem ordinary_residue_entry {m : ℤ} (c : Cover D (I.card + q) m) (hc : CoverLaw D c)
    (r : (logWeightSubcomplex D m : Complex ℂ X.space) ⟶ ordinaryResidueTarget D I)
    (hr : r ≫ ordinaryResidueInclusion D I = (logWeightSubcomplex D m).arrow ≫ residueMap D I)
    (V : Opens X.space) (a : logWeightSubmodule D V (I.card + q) m)
    (b : HolomorphicForm (Y D I) (stratumOpen D I V) q)
    (ha : residueSections D I q V a.val = ordinaryToLogSections (E D I) (stratumOpen D I V) q b) :
    ((r.f ((I.card + q : ℕ) : ℤ)).hom.app (op V)).hom (entry D c V a) = ordinaryEntry D I q V b := by
  let j := inclusionTerm D I q
  let F := sheafToPresheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  letI : Mono (ordinaryResidueInclusion D I) := Sec02OrdinaryResidueFactor.inclusion_mono D I
  haveI : Mono j := by dsimp only [j, inclusionTerm]; infer_instance
  have hmono : Mono (F.map j) := inferInstance
  apply (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app (F.map j)).mp hmono (op V))
  have h := entry_residue D I q c hc r hr V a
  rw [ha] at h
  exact h.trans (Sec02OrdinaryResidueSections.inclusion_on_sections D I q V b).symm

#print axioms entry_residue
#print axioms raw_residue_zero
#print axioms ordinary_residue_entry

end CodexAIGC.Sec02ResidueWeightEvaluation
