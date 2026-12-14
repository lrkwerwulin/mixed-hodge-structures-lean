import CodexAIGCSec02ResidueFoundation
import CodexAIGCSec02ResidueLowerWeightRestriction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.Sec02ResidueLowerWeight

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))

theorem residueSections_eq_zero_of_weight (q : ℕ) (V : Opens X.space) {m : ℤ}
    (hm : m < (I.card : ℤ)) (a : LogarithmicForm D V (I.card + q))
    (ha : LogWeightMembership D V (I.card + q) m a) : residueSections D I q V a = 0 := by
  let h := Sec02ResidueDifferential.derivativeLaw D I q V
  have he : residueSections D I q V = Sec02ResidueLogarithmicSections.linear D I q V h :=
    Sec02ResidueLocalNumerator.uniqueness D I q V _ _ (residueSections_local_formula D I q V)
      (Sec02ResidueLogarithmicSections.law D I q V h)
  rw [he]
  apply Subtype.ext
  change Sec02ResidueCleanHolomorphic.cleanSection a = 0
  exact cleanSection_eq_zero_of_weight a hm ha

private def weightInclusion (p : ℕ) (m : ℤ) :
    logWeightPresheaf D p m ⟶ logFormPresheaf D p where
  app V := ModuleCat.ofHom (logWeightSubmodule D V.unop p m).subtype
  naturality V W f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl

set_option maxHeartbeats 620000 in
private theorem weight_term_zero (r : logarithmicDeRham D ⟶ residueTarget D I)
    (hr : ResidueChainLaw D I r) (q : ℕ) {m : ℤ} (hm : m < (I.card : ℤ)) :
    logWeightSheafInclusion D (I.card + q) m ≫ (logarithmicTermIso D (I.card + q)).inv ≫
      r.f ((I.card + q : ℕ) : ℤ) ≫ (residueTargetTermIso D I q).hom = 0 := by
  let p := I.card + q
  let d := (logarithmicTermIso D p).inv ≫ r.f (p : ℤ) ≫ (residueTargetTermIso D I q).hom
  let P := logWeightPresheaf D p m
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let adj := sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let u := weightInclusion D p m
  let B := (TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map).obj
    (logarithmicFormSheaf (intersectionBoundary D I).divisor q)
  let zeroMap : F.obj P ⟶ B := 0
  change logWeightSheafInclusion D p m ≫ d = 0
  apply (adj.homEquiv P _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change adj.unit.app P ≫ ((F.map u) ≫ d).hom = adj.unit.app P ≫ zeroMap.hom
  have hunit : adj.unit.app P ≫ (F.map u).hom = u ≫ logSectionUnit D p :=
    (adj.unit.naturality u).symm
  change adj.unit.app P ≫ (F.map u).hom ≫ d.hom = adj.unit.app P ≫ zeroMap.hom
  rw [← Category.assoc, hunit, Category.assoc u]
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (d.hom.app V).hom (((logSectionUnit D p).app V).hom a.val) = 0
  have hzero := residueSections_eq_zero_of_weight D I q V.unop hm a.val a.property
  exact (hr q V.unop a.val).trans (by rw [hzero]; exact map_zero _)

set_option maxHeartbeats 680000 in
/-- The actual weight subcomplex in degrees below the codimension is
annihilated by any chain map satisfying the defining residue formula. -/
theorem weight_chain_zero (r : logarithmicDeRham D ⟶ residueTarget D I)
    (hr : ResidueChainLaw D I r) {m : ℤ} (hm : m < (I.card : ℤ)) :
    (logWeightSubcomplex D m).arrow ≫ r = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : (I.card : ℤ) ≤ n
  · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
    have hnq : n = ((I.card + q : ℕ) : ℤ) := by omega
    subst n
    let p := I.card + q
    let e := logarithmicTermIso D p
    let f := residueTargetTermIso D I q
    let u := (logWeightSubcomplex D m).arrow.f (p : ℤ) ≫ e.hom
    let v := logWeightSheafInclusion D p m
    let t := e.inv ≫ r.f (p : ℤ) ≫ f.hom
    have him : imageSubobject u = imageSubobject v :=
      Classical.choose_spec (exists_logWeightSubcomplex D m) p
    have hv : v ≫ t = 0 := weight_term_zero D I r hr q hm
    have harrow : (imageSubobject u).arrow ≫ t = 0 :=
      (congrArg (fun S : Subobject (logarithmicFormSheaf D p) => S.arrow ≫ t = 0) him).mpr
        (imageSubobject_arrow_comp_eq_zero hv)
    have h : u ≫ t = 0 := by
      rw [← imageSubobject_arrow_comp u, Category.assoc, harrow, comp_zero]
    apply (cancel_mono f.hom).1
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, u, t,
      Category.assoc, Iso.hom_inv_id_assoc, zero_comp] using h
  · let E := (intersectionBoundary D I).divisor
    have hzero : IsZero ((logarithmicDeRham E).X (n + -(I.card : ℤ))) :=
      (logarithmicDeRhamNat E).isZero_extend_X ComplexShape.embeddingUpNat _ (by
        intro q hq
        change (q : ℤ) = n + -(I.card : ℤ) at hq
        omega)
    exact ((TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map).map_isZero hzero).eq_of_tgt _ _

#print axioms residueSections_eq_zero_of_weight
#print axioms weight_chain_zero

end CodexAIGC.Sec02ResidueLowerWeight

