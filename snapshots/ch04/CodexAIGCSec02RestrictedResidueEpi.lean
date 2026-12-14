import CodexAIGCSec02OrdinaryResidueSections
import Mathlib.Topology.Sheaves.LocallySurjective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.Sec02RestrictedResidueEpi

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueRestriction

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))

private abbrev Y := (intersectionModel D I).analytic

private abbrev G (q : ℕ) := (ordinaryResidueTarget D I).X ((I.card + q : ℕ) : ℤ)

private def ordinarySection (q : ℕ) (V : Opens X.space)
    (b : HolomorphicForm (Y D I) (stratumOpen D I V) q) : (G D I q).obj.obj (op V) :=
  ((ordinaryResidueTargetTermIso D I q).inv.hom.app (op V)).hom
    (((holomorphicSectionUnit (Y D I) q).app (op (stratumOpen D I V))).hom b)

private theorem ordinarySection_surjective (q : ℕ) (V : Opens X.space) :
    Function.Surjective (ordinarySection D I q V) := by
  letI : IsIso (holomorphicSectionUnit (Y D I) q) := HolomorphicPushPull.unit_isIso (Y D I) q
  let e := ordinaryResidueTargetTermIso D I q
  exact ((ConcreteCategory.bijective_of_isIso (e.inv.hom.app (op V))).comp
    (ConcreteCategory.bijective_of_isIso ((holomorphicSectionUnit (Y D I) q).app (op (stratumOpen D I V))))).2

private theorem ordinarySection_restrict (q : ℕ) {U V : Opens X.space} (h : U ≤ V)
    (b : HolomorphicForm (Y D I) (stratumOpen D I V) q) :
    ((G D I q).obj.map (homOfLE h).op).hom (ordinarySection D I q V b) =
      ordinarySection D I q U (formRestrict (Y D I) (stratumRestriction D I h) q b) := by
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

private theorem term_cover (q : ℕ) :
    ∃ c : logWeightSheaf D (I.card + q) I.card ⟶
        (logWeightSubcomplex D I.card : Complex ℂ X.space).X ((I.card + q : ℕ) : ℤ),
      c ≫ (logWeightSubcomplex D I.card).arrow.f ((I.card + q : ℕ) : ℤ) =
        logWeightSheafInclusion D (I.card + q) I.card ≫ (logarithmicTermIso D (I.card + q)).inv := by
  let p := I.card + q
  let e := logarithmicTermIso D p
  let u := (logWeightSubcomplex D I.card).arrow.f (p : ℤ) ≫ e.hom
  let v := logWeightSheafInclusion D p I.card
  haveI : Mono u := by dsimp only [u]; infer_instance
  have h : imageSubobject u = imageSubobject v :=
    Classical.choose_spec (exists_logWeightSubcomplex D I.card) p
  have hle : imageSubobject v ≤ Subobject.mk u := by
    rw [← h, imageSubobject_mono u]
  let c := factorThruImageSubobject v ≫ Subobject.ofLEMk (imageSubobject v) u hle
  have hc : c ≫ u = v := by
    simp only [c, Category.assoc, Subobject.ofLEMk_comp, imageSubobject_arrow_comp]
  use c
  apply (cancel_mono e.hom).1
  simpa only [u, e, p, v, Category.assoc, Iso.inv_hom_id, Category.comp_id] using hc

private def weightSection (q : ℕ) (V : Opens X.space)
    (a : logWeightSubmodule D V (I.card + q) I.card) :
    (logWeightSheaf D (I.card + q) I.card).obj.obj (op V) :=
  (((sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).unit.app
    (logWeightPresheaf D (I.card + q) I.card)).app (op V)).hom a

private theorem weightSection_image (q : ℕ) (V : Opens X.space)
    (a : logWeightSubmodule D V (I.card + q) I.card) :
    ((logWeightSheafInclusion D (I.card + q) I.card).hom.app (op V)).hom (weightSection D I q V a) =
      ((logSectionUnit D (I.card + q)).app (op V)).hom a.val := by
  let p := I.card + q
  let k : logWeightPresheaf D p I.card ⟶ logFormPresheaf D p :=
    { app := fun U => ModuleCat.ofHom (logWeightSubmodule D U.unop p I.card).subtype
      naturality := by
        intro U W f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro c
        rfl }
  let adj := sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  exact congrArg (fun u => (u.app (op V)).hom a) (adj.unit.naturality k).symm

set_option maxHeartbeats 680000 in
private theorem cover_on_sections (r : logarithmicDeRham D ⟶ residueTarget D I)
    (hr : ResidueChainLaw D I r)
    (f : (logWeightSubcomplex D I.card : Complex ℂ X.space) ⟶ ordinaryResidueTarget D I)
    (hf : f ≫ ordinaryResidueInclusion D I = (logWeightSubcomplex D I.card).arrow ≫ r)
    (q : ℕ) (c : logWeightSheaf D (I.card + q) I.card ⟶
      (logWeightSubcomplex D I.card : Complex ℂ X.space).X ((I.card + q : ℕ) : ℤ))
    (hc : c ≫ (logWeightSubcomplex D I.card).arrow.f ((I.card + q : ℕ) : ℤ) =
      logWeightSheafInclusion D (I.card + q) I.card ≫ (logarithmicTermIso D (I.card + q)).inv)
    (V : Opens X.space) (a : logWeightSubmodule D V (I.card + q) I.card)
    (b : HolomorphicForm (Y D I) (stratumOpen D I V) q)
    (hab : residueSections D I q V a.val =
      ordinaryToLogSections (intersectionBoundary D I).divisor (stratumOpen D I V) q b) :
    ((c ≫ f.f ((I.card + q : ℕ) : ℤ)).hom.app (op V)).hom (weightSection D I q V a) =
      ordinarySection D I q V b := by
  let p := I.card + q
  let j := (ordinaryResidueInclusion D I).f (p : ℤ) ≫ (residueTargetTermIso D I q).hom
  let d := (logarithmicTermIso D p).inv ≫ r.f (p : ℤ) ≫ (residueTargetTermIso D I q).hom
  let v := logWeightSheafInclusion D p I.card
  let a' := weightSection D I q V a
  letI : Mono (ordinaryResidueInclusion D I) := Sec02OrdinaryResidueFactor.inclusion_mono D I
  haveI : Mono j := by dsimp only [j]; infer_instance
  let G := sheafToPresheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  have hj : Mono (G.map j) := inferInstance
  have hmono := (NatTrans.mono_iff_mono_app (G.map j)).mp hj (op V)
  apply (ModuleCat.mono_iff_injective _).mp hmono
  have hh := congrArg (fun u : (logWeightSubcomplex D I.card : Complex ℂ X.space) ⟶ residueTarget D I =>
    u.f (p : ℤ)) hf
  simp only [HomologicalComplex.comp_f] at hh
  have hcomp : (c ≫ f.f (p : ℤ)) ≫ j = v ≫ d := by
    dsimp only [j, d]
    rw [Category.assoc, ← Category.assoc (f.f (p : ℤ)), hh,
      Category.assoc, ← Category.assoc c, hc]
    simp only [Category.assoc, v, p]
  have hval := congrArg (fun u => (u.hom.app (op V)).hom a') hcomp
  change (j.hom.app (op V)).hom (((c ≫ f.f (p : ℤ)).hom.app (op V)).hom a') =
    (d.hom.app (op V)).hom ((v.hom.app (op V)).hom a') at hval
  have himage := congrArg (fun x => (d.hom.app (op V)).hom x) (weightSection_image D I q V a)
  have hres := hr q V a.val
  let E := (intersectionBoundary D I).divisor
  have happ := congrArg (fun u : LogarithmicForm E (stratumOpen D I V) q =>
    ((logSectionUnit E q).app (op (stratumOpen D I V))).hom u) hab
  have hjb := Sec02OrdinaryResidueSections.inclusion_on_sections D I q V b
  exact hval.trans (himage.trans (hres.trans (happ.trans hjb.symm)))

set_option maxHeartbeats 670000 in
/-- Local lifts of ordinary strata sections imply that the original IV–1
factor is an epimorphism of complexes. -/
theorem epi_of_local_lifts (r : logarithmicDeRham D ⟶ residueTarget D I)
    (hr : ResidueChainLaw D I r)
    (f : (logWeightSubcomplex D I.card : Complex ℂ X.space) ⟶ ordinaryResidueTarget D I)
    (hf : f ≫ ordinaryResidueInclusion D I = (logWeightSubcomplex D I.card).arrow ≫ r)
    (hloc : ∀ (q : ℕ) (V : Opens X.space) (b : HolomorphicForm (Y D I) (stratumOpen D I V) q)
      (x : X.space), x ∈ V → ∃ U : Opens X.space, ∃ hUV : U ≤ V, x ∈ U ∧
        ∃ a : logWeightSubmodule D U (I.card + q) I.card,
          residueSections D I q U a.val = ordinaryToLogSections (intersectionBoundary D I).divisor
            (stratumOpen D I U) q (formRestrict (Y D I) (stratumRestriction D I hUV) q b)) :
    Epi f := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  by_cases hn : (I.card : ℤ) ≤ n
  · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
    have hnq : n = ((I.card + q : ℕ) : ℤ) := by omega
    subst n
    obtain ⟨c, hc⟩ := term_cover D I q
    let u := c ≫ f.f ((I.card + q : ℕ) : ℤ)
    haveI : Epi u := by
      apply (TopCat.Sheaf.isLocallySurjective_iff_epi u).mp
      apply (TopCat.Presheaf.isLocallySurjective_iff u.hom).mpr
      intro V t x hx
      obtain ⟨b, rfl⟩ := ordinarySection_surjective D I q V t
      obtain ⟨U, hUV, hxU, a, ha⟩ := hloc q V b x hx
      refine ⟨U, hUV, ⟨weightSection D I q U a, ?_⟩, hxU⟩
      exact (cover_on_sections D I r hr f hf q c hc U a _ ha).trans
        (ordinarySection_restrict D I q hUV b).symm
    exact epi_of_epi_fac (h := u) rfl
  · have hzero : IsZero ((holomorphicDeRham (Y D I)).X (n + -(I.card : ℤ))) :=
      (holomorphicDeRhamNat (Y D I)).isZero_extend_X ComplexShape.embeddingUpNat _ (by
        intro p hp
        change (p : ℤ) = n + -(I.card : ℤ) at hp
        omega)
    exact ((TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map).map_isZero hzero).epi _

#print axioms epi_of_local_lifts

end CodexAIGC.Sec02RestrictedResidueEpi
