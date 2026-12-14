import CodexAIGCCh04Sec01StatementsBase

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogarithmicNegativeWeight

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
  MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
  MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem inclusion_zero (p : ℕ) (m : ℤ) (hm : m < 0) :
    logWeightSheafInclusion D p m = 0 := by
  letI : HasZeroMorphisms (TopCat.Presheaf (ModuleCat ℂ) X.space) :=
    inferInstanceAs (HasZeroMorphisms ((Opens X.space)ᵒᵖ ⥤ ModuleCat ℂ))
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  let α : logWeightPresheaf D p m ⟶ logFormPresheaf D p :=
    { app := fun V => ModuleCat.ofHom (logWeightSubmodule D V.unop p m).subtype
      naturality := by intros; apply ModuleCat.hom_ext; rfl }
  have hα : α = 0 := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change a.val = 0
    have ha : LogWeightMembership D V.unop p m a.val := a.property
    rwa [LogWeightMembership, if_pos hm] at ha
  change F.map α = 0
  rw [hα]
  exact F.map_zero _ _

/-- The original negative weight step is the zero complex. -/
theorem step_zero (m : ℤ) (hm : m < 0) :
    IsZero ((logWeight D).step m : Complex ℂ X.space) := by
  let S := (logWeight D).step m
  apply (IsZero.iff_id_eq_zero _).2
  apply HomologicalComplex.hom_ext
  intro n
  let E := HomologicalComplex.eval (ModuleSheaf ℂ X.space) (.up ℤ) n
  have hs : IsZero ((S : Complex ℂ X.space).X n) := by
    letI : Mono (S.arrow.f n) := inferInstanceAs (Mono (E.map S.arrow))
    by_cases hn : 0 ≤ n
    · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      let i := S.arrow.f (p : ℤ) ≫ (logarithmicTermIso D p).hom
      letI : Mono i := inferInstanceAs (Mono (S.arrow.f (p : ℤ) ≫ (logarithmicTermIso D p).hom))
      have h : imageSubobject i = imageSubobject (logWeightSheafInclusion D p m) :=
        Classical.choose_spec (exists_logWeightSubcomplex D m) p
      rw [imageSubobject_mono, inclusion_zero D p m hm, imageSubobject_zero] at h
      exact IsZero.of_mono_eq_zero i (Subobject.mk_eq_bot_iff_zero.1 h)
    · have hz : IsZero ((logarithmicDeRham D).X n) :=
        (logarithmicDeRhamNat D).isZero_extend_X ComplexShape.embeddingUpNat n (by
          intro p hp
          change (p : ℤ) = n at hp
          omega)
      exact IsZero.of_mono (S.arrow.f n) hz
  exact hs.eq_of_src _ _

theorem graded_zero (m : ℤ) (hm : m < 0) : IsZero ((logWeight D).graded m) := by
  let W := logWeight D
  let p := W.gradedProjection m
  letI : Epi p := inferInstanceAs (Epi (cokernel.π (W.gradedInclusion m)))
  exact IsZero.of_epi p (step_zero D m hm)

theorem grade_zero_projection_isIso : IsIso ((logWeight D).gradedProjection 0) := by
  let W := logWeight D
  let i := W.gradedInclusion 0
  have h : i = 0 := (step_zero D (0-1) (by omega)).eq_of_src _ _
  change IsIso (cokernel.π i)
  rw [h]
  infer_instance

#print axioms step_zero
#print axioms graded_zero
#print axioms grade_zero_projection_isIso

end CodexAIGC.LogarithmicNegativeWeight
