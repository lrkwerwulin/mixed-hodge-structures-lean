import CodexAIGCStacksAffineBlowupBaseChange
import CodexAIGCStacksBlowupOpenComparisonCharts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Graded HomogeneousIdeal

universe u

namespace CodexAIGC.Stacks.Blowup

/-- The affine comparison for isomorphic section rings is itself an isomorphism. -/
private theorem exists_projMap_reesGradedMap_isIso
    {R T : CommRingCat.{u}} (e : R ≅ T) (I : Ideal R) (K : Ideal T)
    (hK : I.map e.hom.hom = K) :
    ∃ h : irrelevant (reesGrading K) ≤
      (irrelevant (reesGrading I)).map (reesGradedMap e.hom.hom I K hK),
      IsIso (Proj.map (reesGradedMap e.hom.hom I K hK) h) ∧
      Proj.map (reesGradedMap e.hom.hom I K hK) h ≫ toSpec I = toSpec K ≫ Spec.map e.hom := by
  subst K
  letI : Algebra R T := e.hom.hom.toAlgebra
  let r : R ≃+* T := e.commRingCatIsoToRingEquiv
  let l : R ≃ₗ[R] T :=
    { r.toEquiv with
      map_add' := r.map_add
      map_smul' := fun a b ↦ r.map_mul a b }
  letI : Module.Flat R T := Module.Flat.of_linearEquiv l.symm
  have h := isPullback_affineBlowupBaseChange (R := R) T I
  have hSpec : IsIso (Spec.map (CommRingCat.ofHom (algebraMap R T))) := by
    change IsIso (Spec.map e.hom)
    infer_instance
  have hIso := h.isIso_fst_of_isIso hSpec
  have hComm := h.w
  unfold affineBlowupBaseChange at hIso hComm
  exact ⟨_, hIso, hComm⟩

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
  (I : Y.IdealSheafData)

theorem irrelevant_le_reesOpenComparison (U : X.affineOpens) :
    irrelevant (reesGrading ((I.comap f).ideal U)) ≤
      (irrelevant (reesGrading (I.ideal (affineImage f U)))).map
        (reesOpenComparison f I U) :=
  (exists_projMap_reesGradedMap_isIso (f.appIso U.1) _ _
    (ideal_map_affineImage_eq f I U)).choose

/-- The blowup chart on an affine open maps to the chart on its image. -/
def blowUpOpenChartMap (U : X.affineOpens) :
    blowUpSpec ((I.comap f).ideal U) ⟶ blowUpSpec (I.ideal (affineImage f U)) :=
  Proj.map (reesOpenComparison f I U) (irrelevant_le_reesOpenComparison f I U)

instance (U : X.affineOpens) : IsIso (blowUpOpenChartMap f I U) :=
  (exists_projMap_reesGradedMap_isIso (f.appIso U.1) _ _
    (ideal_map_affineImage_eq f I U)).choose_spec.1

/-- The chart comparison is a morphism over the given open immersion. -/
@[reassoc]
theorem blowUpOpenChartMap_blowUpToBase (U : X.affineOpens) :
    blowUpOpenChartMap f I U ≫ blowUpChart I (affineImage f U) ≫ blowUpToBase I =
      blowUpChart (I.comap f) U ≫ blowUpToBase (I.comap f) ≫ f := by
  have h := (exists_projMap_reesGradedMap_isIso (f.appIso U.1) _ _
    (ideal_map_affineImage_eq f I U)).choose_spec.2
  change blowUpOpenChartMap f I U ≫ toSpec (I.ideal (affineImage f U)) = _ at h
  have hs : Spec.map (f.appIso U.1).hom ≫ (affineImage f U).2.fromSpec =
      U.2.fromSpec ≫ f := by
    rw [f.appIso_hom']
    exact (affineImage f U).2.SpecMap_appLE_fromSpec f U.2 (f.preimage_image_eq U.1).ge
  have ht {S : Scheme.{u}} (J : S.IdealSheafData) (A : S.affineOpens) :
      blowUpChart J A ≫ blowUpToBase J = toSpec (J.ideal A) ≫ A.2.fromSpec := by
    rw [← (isPullback_blowUpChart J A).w, chartToOpen_eq, Category.assoc,
      IsAffineOpen.isoSpec_inv_ι]
  calc
    _ = (blowUpOpenChartMap f I U ≫ toSpec (I.ideal (affineImage f U))) ≫
        (affineImage f U).2.fromSpec := by simp only [ht, Category.assoc]
    _ = (toSpec ((I.comap f).ideal U) ≫ Spec.map (f.appIso U.1).hom) ≫
        (affineImage f U).2.fromSpec := by rw [h]
    _ = _ := by
      rw [Category.assoc, hs]
      simpa only [Category.assoc] using
        (congrArg (fun a ↦ a ≫ f) (ht (I.comap f) U)).symm

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.irrelevant_le_reesOpenComparison
#print axioms CodexAIGC.Stacks.Blowup.blowUpOpenChartMap
#print axioms CodexAIGC.Stacks.Blowup.blowUpOpenChartMap_blowUpToBase
