import CodexAIGCSec02OrdinaryResidueFactor
import CodexAIGCSheafFactorThroughInclusion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.Sec02OrdinaryResidueSections

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04

private theorem ordinaryToLog_term_normalized {Y : AnalyticManifold}
    (E : SimpleNormalCrossingDivisor Y) (q : ℕ) :
    ∃ k : holomorphicFormPresheaf Y q ⟶ logFormPresheaf E q,
      ((holomorphicDeRhamNat Y).extendXIso ComplexShape.embeddingUpNat rfl).inv ≫
        (ordinaryToLog E).f (q : ℤ) ≫ (logarithmicTermIso E q).hom =
          (presheafToSheaf (Opens.grothendieckTopology Y.space) (ModuleCat ℂ)).map k ∧
      ∀ U : Opens Y.space, k.app (op U) = ModuleCat.ofHom (ordinaryToLogSections E U q) := by
  have hq : ComplexShape.embeddingUpNat.f q = (q : ℤ) := rfl
  simp only [ordinaryToLog, ComplexShape.Embedding.extendFunctor_map,
    HomologicalComplex.extendMap_f _ _ hq, logarithmicTermIso, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨_, rfl, ?_⟩
  intro U
  rfl

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))

set_option maxHeartbeats 590000 in
/-- Under the original term isomorphisms, the ordinary residue inclusion
is the inclusion of regular forms, evaluated on the original open set. -/
theorem inclusion_on_sections (q : ℕ) (V : Opens X.space)
    (a : HolomorphicForm (intersectionModel D I).analytic (stratumOpen D I V) q) :
    ((((ordinaryResidueTargetTermIso D I q).inv ≫
        (ordinaryResidueInclusion D I).f ((I.card + q : ℕ) : ℤ) ≫
          (residueTargetTermIso D I q).hom).hom.app (op V)).hom)
      (((holomorphicSectionUnit (intersectionModel D I).analytic q).app
        (op (stratumOpen D I V))).hom a) =
      (((logSectionUnit (intersectionBoundary D I).divisor q).app (op (stratumOpen D I V))).hom)
        (ordinaryToLogSections (intersectionBoundary D I).divisor (stratumOpen D I V) q a) := by
  let Y := (intersectionModel D I).analytic
  let E := (intersectionBoundary D I).divisor
  let g := (intersectionModel D I).map
  let P := TopCat.Sheaf.pushforward (ModuleCat ℂ) g
  let F := presheafToSheaf (Opens.grothendieckTopology Y.space) (ModuleCat ℂ)
  let U := stratumOpen D I V
  let e := (holomorphicDeRhamNat Y).extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)
  let f := logarithmicTermIso E q
  let u := ordinaryToLog E
  obtain ⟨k, hk, happ⟩ := ordinaryToLog_term_normalized E q
  have hshift := HolomorphicPushPull.shift_normalized (directImageComplexMap ℂ g u) I.card q
  have h := congrArg (fun v => (P.mapIso e).inv ≫ v ≫ (P.mapIso f).hom) hshift
  have hpush : (directImageComplexMap ℂ g u).f (q : ℤ) = P.map (u.f (q : ℤ)) := rfl
  have he : (ordinaryResidueTargetTermIso D I q).inv ≫
      (ordinaryResidueInclusion D I).f ((I.card + q : ℕ) : ℤ) ≫ (residueTargetTermIso D I q).hom =
      P.map e.inv ≫ P.map (u.f (q : ℤ)) ≫ P.map f.hom := by
    simpa only [ordinaryResidueTargetTermIso, residueTargetTermIso, Iso.trans_inv, Iso.trans_hom,
      Category.assoc, ordinaryResidueInclusion, Functor.mapIso_inv, Functor.mapIso_hom, hpush] using h
  rw [he, ← P.map_comp, ← P.map_comp]
  have hm : e.inv ≫ u.f (q : ℤ) ≫ f.hom = F.map k := hk
  rw [hm]
  have hunit : holomorphicSectionUnit Y q ≫ (F.map k).hom = k ≫ logSectionUnit E q :=
    ((sheafificationAdjunction (Opens.grothendieckTopology Y.space) (ModuleCat ℂ)).unit.naturality k).symm
  have hval := congrArg (fun u => (u.app (op U)).hom a) hunit
  change ((F.map k).hom.app (op U)).hom (((holomorphicSectionUnit Y q).app (op U)).hom a) =
      ((logSectionUnit E q).app (op U)).hom ((k.app (op U)).hom a) at hval
  rw [happ U] at hval
  exact hval

#print axioms inclusion_on_sections

set_option maxHeartbeats 680000 in
/-- A regular lift of each weight section suffices for the factorization
through the ordinary term of Lemma 4.6. -/
theorem weightTermLift_of_sections (r : logarithmicDeRham D ⟶ residueTarget D I)
    (hr : ResidueChainLaw D I r)
    (hregular : ∀ (q : ℕ) (V : Opens X.space)
      (a : logWeightSubmodule D V (I.card + q) I.card),
      ∃ b : HolomorphicForm (intersectionModel D I).analytic (stratumOpen D I V) q,
        ordinaryToLogSections (intersectionBoundary D I).divisor (stratumOpen D I V) q b =
          residueSections D I q V a.val) :
    Sec02OrdinaryResidueFactor.WeightTermLift D I r := by
  intro q
  let p := I.card + q
  let P := logWeightPresheaf D p I.card
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let G := sheafToPresheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let adj := sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let j := (ordinaryResidueInclusion D I).f (p : ℤ)
  let f := logWeightSheafInclusion D p I.card ≫ (logarithmicTermIso D p).inv ≫ r.f (p : ℤ)
  let e := ordinaryResidueTargetTermIso D I q
  let t := residueTargetTermIso D I q
  let E := (intersectionBoundary D I).divisor
  change ∃ u : F.obj P ⟶ _, u ≫ j = f
  refine SheafFactorThroughInclusion.exists_of_sections P j f ?_ ?_
  · letI : Mono (ordinaryResidueInclusion D I) := Sec02OrdinaryResidueFactor.inclusion_mono D I
    letI : Mono j := by dsimp [j]; infer_instance
    have hj : Mono (G.map j) := inferInstance
    intro V
    have hmono := (NatTrans.mono_iff_mono_app (G.map j)).mp hj V
    exact (ModuleCat.mono_iff_injective _).mp hmono
  · intro V a
    let U := stratumOpen D I V.unop
    obtain ⟨b, hb⟩ := hregular q V.unop a
    let b' := (e.inv.hom.app V).hom
      (((holomorphicSectionUnit (intersectionModel D I).analytic q).app (op U)).hom b)
    refine ⟨b', ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (t.hom.hom.app V)).1
    let k : P ⟶ logFormPresheaf D p :=
      { app := fun W => ModuleCat.ofHom (logWeightSubmodule D W.unop p I.card).subtype
        naturality := fun _ _ _ => by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          rfl }
    have hunit : adj.unit.app P ≫ (F.map k).hom = k ≫ logSectionUnit D p :=
      (adj.unit.naturality k).symm
    have hval := congrArg (fun v => (v.app V).hom a) hunit
    change ((F.map k).hom.app V).hom (((adj.unit.app P).app V).hom a) =
      ((logSectionUnit D p).app V).hom a.val at hval
    rw [Adjunction.homEquiv_unit]
    change ((e.inv ≫ j ≫ t.hom).hom.app V).hom
        (((holomorphicSectionUnit (intersectionModel D I).analytic q).app (op U)).hom b) =
      ((((logarithmicTermIso D p).inv ≫ r.f (p : ℤ) ≫ t.hom).hom.app V).hom)
        (((logWeightSheafInclusion D p I.card).hom.app V).hom
          (((adj.unit.app P).app V).hom a))
    have hpre : ((logWeightSheafInclusion D p I.card).hom.app V).hom
        (((adj.unit.app P).app V).hom a) = ((logSectionUnit D p).app V).hom a.val := hval
    have hR := congrArg (fun x =>
      (((logarithmicTermIso D p).inv ≫ r.f (p : ℤ) ≫ t.hom).hom.app V).hom x) hpre
    have hL := inclusion_on_sections D I q V.unop b
    have hunit_b := congrArg (fun x : LogarithmicForm E U q => ((logSectionUnit E q).app (op U)).hom x) hb
    exact hL.trans (hunit_b.trans ((hr q V.unop a.val).symm.trans hR.symm))

#print axioms weightTermLift_of_sections

end CodexAIGC.Sec02OrdinaryResidueSections

