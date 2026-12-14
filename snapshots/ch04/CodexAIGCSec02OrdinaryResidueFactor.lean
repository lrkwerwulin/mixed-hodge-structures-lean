import CodexAIGCSec02ResidueFoundation
import CodexAIGCOrdinaryToLogMono
import CodexAIGCComplexMonoFactor

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.Sec02OrdinaryResidueFactor

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (I : Finset (Fin D.count))

theorem inclusion_mono : Mono (ordinaryResidueInclusion D I) := by
  let E := (intersectionBoundary D I).divisor
  let g := (intersectionModel D I).map
  let F := TopCat.Sheaf.pushforward (ModuleCat ℂ) g
  letI : F.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) g).isRightAdjoint
  letI : Mono (ordinaryToLog E) := OrdinaryToLogMono.ordinaryToLog_mono E
  apply HomologicalComplex.mono_of_mono_f
  intro n
  change Mono (F.map ((ordinaryToLog E).f (n + -(I.card : ℤ))))
  infer_instance

private theorem weight_inclusion_mono (p : ℕ) (m : ℤ) :
    Mono (logWeightSheafInclusion D p m) := by
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  have hm (u : logWeightPresheaf D p m ⟶ logFormPresheaf D p)
      (hu : ∀ V, u.app V = ModuleCat.ofHom (logWeightSubmodule D V.unop p m).subtype) :
      Mono (F.map u) := by
    haveI : Mono u := by
      apply (NatTrans.mono_iff_mono_app _).mpr
      intro V
      rw [hu V]
      exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    infer_instance
  unfold logWeightSheafInclusion
  refine hm _ ?_
  intro V
  rfl

/-- The geometric lifting condition, stated on the actual sheafifications
of weight sections. -/
def WeightTermLift (r : logarithmicDeRham D ⟶ residueTarget D I) : Prop :=
  ∀ q : ℕ,
    ∃ u : logWeightSheaf D (I.card + q) I.card ⟶
        (ordinaryResidueTarget D I).X ((I.card + q : ℕ) : ℤ),
      u ≫ (ordinaryResidueInclusion D I).f ((I.card + q : ℕ) : ℤ) =
        logWeightSheafInclusion D (I.card + q) I.card ≫
          (logarithmicTermIso D (I.card + q)).inv ≫ r.f ((I.card + q : ℕ) : ℤ)

set_option maxHeartbeats 570000 in
/-- The defining term images of the original weight subcomplex transport
the geometric lifting condition into the actual complexes of Lemma 4.6. -/
theorem existsUnique_of_weight_term (r : logarithmicDeRham D ⟶ residueTarget D I)
    (h : WeightTermLift D I r) :
    ∃! f : (logWeightSubcomplex D I.card : Complex ℂ X.space) ⟶ ordinaryResidueTarget D I,
      f ≫ ordinaryResidueInclusion D I = (logWeightSubcomplex D I.card).arrow ≫ r := by
  letI : Mono (ordinaryResidueInclusion D I) := inclusion_mono D I
  apply ComplexMonoFactor.existsUnique
  intro n
  by_cases hn : (I.card : ℤ) ≤ n
  · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
    have hnq : n = ((I.card + q : ℕ) : ℤ) := by omega
    subst n
    let p := I.card + q
    let e := logarithmicTermIso D p
    let u := (logWeightSubcomplex D I.card).arrow.f (p : ℤ) ≫ e.hom
    let v := logWeightSheafInclusion D p I.card
    haveI : Mono u := inferInstance
    haveI : Mono v := weight_inclusion_mono D p I.card
    have himage : imageSubobject u = imageSubobject v :=
      Classical.choose_spec (exists_logWeightSubcomplex D I.card) p
    have hle : Subobject.mk u ≤ Subobject.mk v := by
      rw [← imageSubobject_mono u, ← imageSubobject_mono v, himage]
    let a := Subobject.ofMkLEMk u v hle
    have ha : a ≫ v = u := Subobject.ofMkLEMk_comp hle
    obtain ⟨b, hb⟩ := h q
    refine ⟨a ≫ b, ?_⟩
    change (a ≫ b) ≫ (ordinaryResidueInclusion D I).f (p : ℤ) =
      (logWeightSubcomplex D I.card).arrow.f (p : ℤ) ≫ r.f (p : ℤ)
    rw [Category.assoc, hb, ← Category.assoc a, ha]
    simp only [u, e, p, Category.assoc, Iso.hom_inv_id_assoc]
  · let E := (intersectionBoundary D I).divisor
    have hzero : IsZero ((logarithmicDeRham E).X (n + -(I.card : ℤ))) :=
      (logarithmicDeRhamNat E).isZero_extend_X ComplexShape.embeddingUpNat _ (by
        intro q hq
        change (q : ℤ) = n + -(I.card : ℤ) at hq
        omega)
    refine ⟨0, ?_⟩
    exact ((TopCat.Sheaf.pushforward (ModuleCat ℂ) (intersectionModel D I).map).map_isZero hzero).eq_of_tgt _ _

#print axioms inclusion_mono
#print axioms existsUnique_of_weight_term

end CodexAIGC.Sec02OrdinaryResidueFactor

