import CodexAIGCKoszulDiagonalCycleTransport
import CodexAIGCKoszulDiagonalSectionLocality

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.KoszulDiagonalCycleNormalization

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  LogWeightPresheafComplex KoszulTopComplexCycle KoszulTopCoefficientClasses
  KoszulTopSectionNormalization HomologyCycleClassNormalization
  LogWeightDiagonalStalkRepresentatives PresheafExtendNatSectionNormalization

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ)
  (h₀ : ClosedUnderDerivative D (m : ℤ))
  (h₁ : ClosedUnderDerivative D ((m+1 : ℕ) : ℤ))
  (hW : ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
    LogWeightMembership D V p (m : ℤ) a →
      LogWeightMembership D V p ((m+1 : ℕ) : ℤ) a)
  (x : X.space) (c : AdaptedChart D.component x) (V : Opens X.space) (hx : x ∈ V)
  (hV : (V : Set X.space) ⊆ c.chart.val.source)
  (f : sourceComplex D (m+1) ⟶
    (logWeightSubcomplex D ((m+1 : ℕ) : ℤ) : CochainComplex (ModuleSheaf ℂ X.space) ℤ))
  (hf : PureFormula D (m+1) f)

private abbrev point := LogWeightDiagonalStalkIso.point (X := X) x
private abbrev ambient :=
  (logWeightSubcomplex D ((m+1 : ℕ) : ℤ)).arrow.f ((m+1 : ℕ) : ℤ) ≫
    (logarithmicTermIso D (m+1)).hom

include hf in
private theorem source_ambient_stalk
    (a : DiagonalCycleBasisCriterion.Coeff m c) :
    (point x).map (ambient D m)
      ((point x).map (f.f ((m+1 : ℕ) : ℤ)) (cycleSum c V hx hV m a).val) =
      TopCat.Presheaf.germ ((logarithmicFormSheaf D (m+1)).obj) V x hx
        ((logSectionUnit D (m+1)).app (op V)
          (KoszulDiagonalSectionGenerators.combination c V hV m
            (DiagonalActiveFaceCoefficients.lift c a))) := by
  have hc := ConcreteCategory.congr_hom
    ((point x).map_comp (f.f ((m+1 : ℕ) : ℤ)) (ambient D m))
      (cycleSum c V hx hV m a).val
  have hv := congrArg ((point x).map (f.f ((m+1 : ℕ) : ℤ) ≫ ambient D m))
    (cycleSum_value c V hx hV m a)
  have hg := TopCat.Presheaf.stalkFunctor_map_germ_apply V x hx
    (f.f ((m+1 : ℕ) : ℤ) ≫ ambient D m).hom (sectionSum c V hV m a)
  exact hc.symm.trans (hv.trans (hg.trans
    (congrArg (TopCat.Presheaf.germ ((logarithmicFormSheaf D (m+1)).obj) V x hx)
      (sectionSum_ambient c m f hf V hV a))))

private theorem weighted_ambient_stalk (U : Opens X.space) (hxU : x ∈ U)
    (b : logWeightSubmodule D U (m+1) ((m+1 : ℕ) : ℤ)) :
    (point x).map (ambient D m)
      (((LogWeightDiagonalStalkIso.stepIso D ((m+1 : ℕ) : ℤ) h₁ x).hom.f
        ((m+1 : ℕ) : ℤ))
          (TopCat.Presheaf.germ ((intComplex D _ h₁).X ((m+1 : ℕ) : ℤ)) U x hxU
            ((termIso (natComplex D _ h₁) (m+1) U).inv b))) =
      TopCat.Presheaf.germ ((logarithmicFormSheaf D (m+1)).obj) U x hxU
        ((logSectionUnit D (m+1)).app (op U) b.val) := by
  rw [LogWeightStepSectionNormalization.step_stalk_germ]
  have hg := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
    (ambient D m).hom
      (LogWeightStepSectionNormalization.section D ((m+1 : ℕ) : ℤ) h₁ (m+1) U b)
  exact hg.trans (congrArg (TopCat.Presheaf.germ ((logarithmicFormSheaf D (m+1)).obj) U x hxU)
    (LogWeightStepSectionNormalization.section_ambient D _ h₁ (m+1) U b))

include hf in
/-- The actual projected Phi cycle map satisfies the raw representative
normalization solely from its actual defining scalar-unit formula. -/
theorem normalizes :
    DiagonalCycleBasisCriterion.Normalizes D m h₀ h₁ hW x c
      (KoszulDiagonalCycleTransport.cycles D m h₀ h₁ hW x c V hx hV f) := by
  intro a U hxU hU b hb
  let P := point x
  let E := LogWeightDiagonalStalkIso.iso D m h₀ h₁ hW x
  let r := cokernel.π (rawInclusion D m h₀ h₁ hW)
  let π := (logWeight D).gradedProjection ((m+1 : ℕ) : ℤ)
  let u := TopCat.Presheaf.germ ((intComplex D _ h₁).X ((m+1 : ℕ) : ℤ)) U x hxU
    ((termIso (natComplex D _ h₁) (m+1) U).inv b)
  have hc : TopCat.Presheaf.germ ((logarithmicFormSheaf D (m+1)).obj) V x hx
      ((logSectionUnit D (m+1)).app (op V)
        (KoszulDiagonalSectionGenerators.combination c V hV m
          (DiagonalActiveFaceCoefficients.lift c a))) =
      TopCat.Presheaf.germ ((logarithmicFormSheaf D (m+1)).obj) U x hxU
        ((logSectionUnit D (m+1)).app (op U) b.val) := by
    rw [hb]
    have hraw := KoszulDiagonalSectionLocality.combination_germ c V hx hV U hxU hU m
      (DiagonalActiveFaceCoefficients.lift c a)
    have h := congrArg ((TopCat.Presheaf.stalkFunctor (ModuleCat ℂ) x).map
      (logSectionUnit D (m+1))) hraw
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply] at h
    exact h
  have hupper : P.map (f.f ((m+1 : ℕ) : ℤ)) (cycleSum c V hx hV m a).val =
      ((LogWeightDiagonalStalkIso.stepIso D ((m+1 : ℕ) : ℤ) h₁ x).hom.f
        ((m+1 : ℕ) : ℤ)) u := by
    letI : IsIso ((logWeightSubcomplex D ((m+1 : ℕ) : ℤ)).arrow.f
        ((m+1 : ℕ) : ℤ)) :=
      LogarithmicWeightBelow.full_at D (m+1) ((m+1 : ℕ) : ℤ) (le_refl _)
    letI : IsIso (ambient D m) := by dsimp only [ambient]; infer_instance
    apply (ModuleCat.mono_iff_injective (P.map (ambient D m))).1 (by infer_instance)
    exact (source_ambient_stalk D m x c V hx hV f hf a).trans
      (hc.trans (weighted_ambient_stalk D m h₁ x U hxU b).symm)
  have hprojection := ConcreteCategory.congr_hom
    (congrArg (fun g => g.f ((m+1 : ℕ) : ℤ))
      (LogWeightDiagonalStalkIso.stalk_projection D m h₀ h₁ hW x)) u
  change (E.hom.f ((m+1 : ℕ) : ℤ))
      ((TopCat.Presheaf.stalkFunctor (ModuleCat ℂ) x).map (r.f ((m+1 : ℕ) : ℤ)) u) =
    P.map (π.f ((m+1 : ℕ) : ℤ))
      (((LogWeightDiagonalStalkIso.stepIso D ((m+1 : ℕ) : ℤ) h₁ x).hom.f
        ((m+1 : ℕ) : ℤ)) u) at hprojection
  have hrg := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
    (r.f ((m+1 : ℕ) : ℤ)) ((termIso (natComplex D _ h₁) (m+1) U).inv b)
  have hprojection' := (congrArg (E.hom.f ((m+1 : ℕ) : ℤ)) hrg).symm.trans hprojection
  have hinv : (E.hom.f ((m+1 : ℕ) : ℤ))
      (KoszulDiagonalCycleTransport.cycles D m h₀ h₁ hW x c V hx hV f a).val =
      P.map ((f ≫ π).f ((m+1 : ℕ) : ℤ)) (cycleSum c V hx hV m a).val :=
    ConcreteCategory.congr_hom
      (congrArg (fun g => g.f ((m+1 : ℕ) : ℤ)) E.inv_hom_id) _
  apply (ModuleCat.mono_iff_injective (E.hom.f ((m+1 : ℕ) : ℤ))).1 (by infer_instance)
  calc
    _ = P.map ((f ≫ π).f ((m+1 : ℕ) : ℤ)) (cycleSum c V hx hV m a).val := hinv
    _ = P.map (π.f ((m+1 : ℕ) : ℤ))
        (P.map (f.f ((m+1 : ℕ) : ℤ)) (cycleSum c V hx hV m a).val) :=
      ConcreteCategory.congr_hom (P.map_comp (f.f ((m+1 : ℕ) : ℤ))
        (π.f ((m+1 : ℕ) : ℤ))) _
    _ = P.map (π.f ((m+1 : ℕ) : ℤ))
        (((LogWeightDiagonalStalkIso.stepIso D ((m+1 : ℕ) : ℤ) h₁ x).hom.f
          ((m+1 : ℕ) : ℤ)) u) := congrArg (P.map (π.f ((m+1 : ℕ) : ℤ))) hupper
    _ = _ := hprojection'.symm

include h₀ h₁ hW c V hx hV hf in
theorem homologyMap_bijective :
    Function.Bijective (ShortComplex.homologyMap
      (adjacentMap D (m+1) (f ≫ (logWeight D).gradedProjection ((m+1 : ℕ) : ℤ)) x)) :=
  KoszulDiagonalCycleTransport.homologyMap_bijective D m h₀ h₁ hW x c V hx hV f
    (normalizes D m h₀ h₁ hW x c V hx hV f hf)

end CodexAIGC.KoszulDiagonalCycleNormalization

#print axioms CodexAIGC.KoszulDiagonalCycleNormalization.normalizes
#print axioms CodexAIGC.KoszulDiagonalCycleNormalization.homologyMap_bijective
