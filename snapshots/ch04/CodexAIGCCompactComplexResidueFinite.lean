import CodexAIGCCompactStratumOrdinaryFinite
import CodexAIGCCh04HolomorphicHypercohomology
import CodexAIGCPetersSteenbrinkCh04Sec03Comparison
import CodexAIGCPetersSteenbrinkCh04Sec02Residue
import CodexAIGCFiniteClosedPushforward
import CodexAIGCFiniteSigmaClosedCover
import CodexAIGCNativeSheafWeightedComparisonGrading
import CodexAIGCSubcomplexOfDegreeSubobjects
import CodexAIGCNativeComplexDerivedGlobalSectionsLowerBound

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.CompactComplexResidueFinite

open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem stratumPushforward_preservesHomology (R : Type) [CommRing R] (m : ℕ) :
    (TopCat.Sheaf.pushforward (ModuleCat R) (multipleIntersectionModel D m).map).PreservesHomology := by
  let A := multipleIntersectionModel D m
  let U := FiniteSigmaClosedCover.piece A.underlying
  apply FiniteClosedPushforward.preservesHomology R A.map U
  · exact FiniteSigmaClosedCover.disjoint A.underlying
  · exact FiniteSigmaClosedCover.cover A.underlying
  · intro I
    exact FiniteSigmaClosedCover.closed_restriction A.underlying A.map
      (fun J : IntersectionIndex D m => (intersectionInclusion D J.val).hom)
      (fun J => (intersectionSet_closed D J.val).isClosedEmbedding_subtypeVal)
      (by
        intro J z
        change multipleIntersectionMap D m (A.underlying (A.underlying.symm ⟨J, z⟩)) = z.val
        rw [A.underlying.apply_symm_apply]
        rfl) I

set_option maxHeartbeats 180000 in
/-- On the actual finite disjoint union of closed strata, the prescribed map
from direct to derived image is a quasi-isomorphism for every bounded-below complex. -/
theorem stratumDirectImage_quasiIso (R : Type) [CommRing R] (m : ℕ)
    (C : CochainComplex.Plus (ModuleSheaf R (multipleIntersectionModel D m).analytic.space)) :
    QuasiIso (directImageToDerived R (multipleIntersectionModel D m).map C) := by
  let A := multipleIntersectionModel D m
  let S := A.analytic.space
  let n := nativePlusLowerBound R S C
  letI : C.obj.IsStrictlyGE n := Classical.choose_spec C.property
  let a := nativeComplexInjectiveReplacementι R S C.obj n
  let F := TopCat.Sheaf.pushforward (ModuleCat R) A.map
  haveI : F.Additive := ⟨by intros; rfl⟩
  haveI : QuasiIso a := nativeComplexInjectiveReplacementι_quasiIso R S C.obj n
  haveI : F.PreservesHomology := stratumPushforward_preservesHomology D R m
  haveI : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map a) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology a F
  haveI : QuasiIso (directImageComplexMap R A.map a ≫
      (DirectImageCochainFunctor.nativeIso R A.map _).hom) := by
    rw [DirectImageCochainFunctor.nativeIso_naturality]
    infer_instance
  exact quasiIso_of_comp_right (directImageComplexMap R A.map a)
    (DirectImageCochainFunctor.nativeIso R A.map _).hom

set_option maxHeartbeats 180000 in
/-- The isomorphism uses the corrected IV–2 residue, the prescribed direct
image, and the constant augmentation on the actual stratum. -/
def residueGradeIso (m : ℕ) (k : ℤ) :
    hypercohomology ℂ X.space (weightedGradedPlus (logBifiltered D).weightFrontend (m : ℤ)) k ≅
      ordinaryCohomology ℂ (multipleIntersectionModel D m).analytic.space (k - (m : ℤ)) := by
  let A := multipleIntersectionModel D m
  let C := holomorphicPlus A.analytic
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)
  let G := weightedGradedPlus (logBifiltered D).weightFrontend (m : ℤ)
  let P := shiftPlus ℂ X.space (directImagePlus ℂ A.map C) (-(m : ℤ))
  let r : G.obj ⟶ P.obj := gradedResidue D m
  letI : IsIso r := lemma_4_6_graded_isomorphism D m
  let e : G ≅ P := ObjectProperty.isoMk _ (asIso r)
  let e₀ : hypercohomology ℂ X.space G k ≅ hypercohomology ℂ X.space P k :=
    (nativeHypercohomologyFunctor ℂ X.space k).mapIso (W.Q.mapIso e)
  let e₁ : hypercohomology ℂ X.space P k ≅
      hypercohomology ℂ X.space (directImagePlus ℂ A.map C) (k + -(m : ℤ)) :=
    hypercohomologyShiftIso ℂ X.space (directImagePlus ℂ A.map C) (-(m : ℤ)) k
  let e₂ := directImageHyperIso ℂ A.map C (stratumDirectImage_quasiIso D ℂ m C) (k + -(m : ℤ))
  rw [sub_eq_add_neg]
  exact e₀ ≪≫ e₁ ≪≫ e₂ ≪≫ (ordinaryHolomorphicHyperIso A.analytic (k + -(m : ℤ))).symm

set_option maxHeartbeats 140000 in
private theorem inclusion_negative (p : ℕ) (m : ℤ) (hm : m < 0) :
    logWeightSheafInclusion D p m = 0 := by
  let α : logWeightPresheaf D p m ⟶ logFormPresheaf D p :=
    { app := fun V => ModuleCat.ofHom (logWeightSubmodule D V.unop p m).subtype
      naturality := by intros; rfl }
  have hα : α = 0 := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change a.val = 0
    have ha : LogWeightMembership D V.unop p m a.val := a.property
    rwa [LogWeightMembership, if_pos hm] at ha
  let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  change F.map α = 0
  rw [hα, F.map_zero]

set_option maxHeartbeats 140000 in
private theorem step_negative (m : ℤ) (hm : m < 0) (i : ℤ) :
    IsZero ((logWeightSubcomplex D m : CochainComplex (ModuleSheaf ℂ X.space) ℤ).X i) := by
  let B := logWeightSubcomplex D m
  let F := HomologicalComplex.eval (ModuleSheaf ℂ X.space) (.up ℤ) i
  letI : Mono (B.arrow.f i) := inferInstanceAs (Mono (F.map B.arrow))
  by_cases h : 0 ≤ i
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h
    let e := logarithmicTermIso D p
    let u := B.arrow.f (p : ℤ) ≫ e.hom
    letI : Mono u := show Mono (B.arrow.f (p : ℤ) ≫ e.hom) from inferInstance
    have h := (Classical.choose_spec (exists_logWeightSubcomplex D m)) p
    change imageSubobject u = imageSubobject (logWeightSheafInclusion D p m) at h
    exact SubcomplexOfDegreeSubobjects.isZero_of_image_bot u
      (h.trans (by rw [inclusion_negative D p m hm, imageSubobject_zero]))
  · letI : (logarithmicDeRham D).IsStrictlyGE 0 :=
      inferInstanceAs (CochainComplex.IsStrictlyGE
        ((logarithmicDeRhamNat D).extend ComplexShape.embeddingUpNat) 0)
    exact IsZero.of_mono (B.arrow.f i) ((logarithmicDeRham D).isZero_of_isStrictlyGE 0 i (by omega))

set_option maxHeartbeats 140000 in
theorem negativeGrade_isZero (m k : ℤ) (hm : m < 0) :
    IsZero (hypercohomology ℂ X.space (weightedGradedPlus (logBifiltered D).weightFrontend m) k) := by
  let W := logWeight D
  let G := weightedGradedPlus (logBifiltered D).weightFrontend m
  letI : G.obj.IsStrictlyGE (k + 1) := (CochainComplex.isStrictlyGE_iff _ _).mpr (by
    intro i hi
    let F := HomologicalComplex.eval (ModuleSheaf ℂ X.space) (.up ℤ) i
    let p := W.gradedProjection m
    letI : Epi p := inferInstanceAs (Epi (cokernel.π (W.gradedInclusion m)))
    letI : Epi (p.f i) := inferInstanceAs (Epi (F.map p))
    exact IsZero.of_epi (p.f i) (step_negative D m hm i))
  exact nativeHypercohomology_isZero_of_isStrictlyGE ℂ X.space G (k + 1) k (by omega)

theorem gradeFinite [CompactSpace X.space] (m k : ℤ) :
    Module.Finite ℂ
      (hypercohomology ℂ X.space (weightedGradedPlus (logBifiltered D).weightFrontend m) k) := by
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    letI := MixedHodge.ContinuousSingular.compactStratum_ordinaryCohomologyFinite ℂ D n
      (k - (n : ℤ))
    exact Module.Finite.equiv (residueGradeIso D n k).symm.toLinearEquiv
  · letI := ModuleCat.subsingleton_of_isZero (negativeGrade_isZero D m k (by omega))
    infer_instance

end CodexAIGC.CompactComplexResidueFinite

#print axioms CodexAIGC.CompactComplexResidueFinite.stratumDirectImage_quasiIso
#print axioms CodexAIGC.CompactComplexResidueFinite.residueGradeIso
#print axioms CodexAIGC.CompactComplexResidueFinite.negativeGrade_isZero
#print axioms CodexAIGC.CompactComplexResidueFinite.gradeFinite
