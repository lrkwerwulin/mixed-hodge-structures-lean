import CodexAIGCHodgeDeRhamUnderlyingRealization
import CodexAIGCNativeFlatHypercohomologyRestrictionNaturality

/-! Compare the mate of the chapter's filtered zigzag with the mate of
its Godement coefficient morphism. Both target maps are kept explicit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory

namespace CodexAIGC.HodgeDeRhamCoefficientMate

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.Comparison

/-- The direct Godement morphism changing coefficients to `ℂ`. -/
def coefficientComparison {R : Type} [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (σ : R →+* ℂ) :
    SourceLinearSheafComparison X.space σ (godementDirectImagePlus R D)
      (godementDirectImagePlus ℂ D) :=
  .direct (ObjectProperty.homMk (godementCoefficient D σ))

theorem tail {R : Type} [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (σ : R →+* ℂ) (hσ : σ.Flat) (n : ℤ) :
    sourceLinearSheafHypercohomologyMate X.space σ hσ (hodgeDeRhamBetaUnderlying D σ) n ≫
      (hypercohomologyComparisonFunctor X.space ℂ n).map
        (logToPunctured D ≫ puncturedToDerivedOpen D) =
    sourceLinearSheafHypercohomologyMate X.space σ hσ (coefficientComparison D σ) n ≫
      (hypercohomologyComparisonFunctor X.space ℂ n).map (godementToDerivedOpen D) := by
  let H := hypercohomologyComparisonFunctor X.space R n
  let J := hypercohomologyComparisonFunctor X.space ℂ n
  let r := restrictPlusFunctor X.space σ
  let U := ModuleCat.restrictScalars σ
  let adj := ModuleCat.extendRestrictScalarsAdj σ
  let u := logToPunctured D ≫ puncturedToDerivedOpen D
  let v := godementToDerivedOpen D
  let a := (hodgeDeRhamBetaUnderlying D σ).realize H
    (hypercohomologyComparisonFunctor_inverts X.space R n)
  let b : godementDirectImagePlus R D ⟶ r.obj (godementDirectImagePlus ℂ D) :=
    ObjectProperty.homMk (godementCoefficient D σ)
  let e (C : CochainComplex.Plus (ModuleSheaf ℂ X.space)) :=
    (flatRestrictHypercohomologyIso X.space σ hσ C n).hom
  have ha := HodgeDeRhamUnderlyingRealization.tail_factor D σ H
    (hypercohomologyComparisonFunctor_inverts X.space R n)
  have h : a ≫ H.map (r.map u) = H.map b ≫ H.map (r.map v) := by
    simpa only [u, Functor.map_comp, Category.assoc] using ha
  have hu : H.map (r.map u) ≫ e _ = e _ ≫ U.map (J.map u) :=
    flatRestrictHypercohomologyIso_naturality X.space σ hσ u n
  have hv : H.map (r.map v) ≫ e _ = e _ ≫ U.map (J.map v) :=
    flatRestrictHypercohomologyIso_naturality X.space σ hσ v n
  have he : (a ≫ e _) ≫ U.map (J.map u) =
      (H.map b ≫ e _) ≫ U.map (J.map v) := by
    simp only [Category.assoc, ← hu, ← hv]
    simpa only [Category.assoc] using congrArg (fun f => f ≫ e _) h
  unfold sourceLinearSheafHypercohomologyMate coefficientComparison
  rw [PseudoMorphism.realize_direct, ← adj.homEquiv_naturality_right_symm,
    ← adj.homEquiv_naturality_right_symm]
  exact congrArg ((adj.homEquiv _ _).symm) he

theorem isIso_iff {R : Type} [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (σ : R →+* ℂ) (hσ : σ.Flat) (n : ℤ)
    (logTail : IsIso ((hypercohomologyComparisonFunctor X.space ℂ n).map
      (logToPunctured D ≫ puncturedToDerivedOpen D)))
    (godementTail : IsIso ((hypercohomologyComparisonFunctor X.space ℂ n).map
      (godementToDerivedOpen D))) :
    IsIso (sourceLinearSheafHypercohomologyMate X.space σ hσ (hodgeDeRhamBetaUnderlying D σ) n) ↔
    IsIso (sourceLinearSheafHypercohomologyMate X.space σ hσ (coefficientComparison D σ) n) := by
  let u := (hypercohomologyComparisonFunctor X.space ℂ n).map
    (logToPunctured D ≫ puncturedToDerivedOpen D)
  let v := (hypercohomologyComparisonFunctor X.space ℂ n).map (godementToDerivedOpen D)
  let a := sourceLinearSheafHypercohomologyMate X.space σ hσ (hodgeDeRhamBetaUnderlying D σ) n
  let b := sourceLinearSheafHypercohomologyMate X.space σ hσ (coefficientComparison D σ) n
  have h : a ≫ u = b ≫ v := tail D σ hσ n
  letI : IsIso u := logTail
  letI : IsIso v := godementTail
  change IsIso a ↔ IsIso b
  constructor
  · intro ha
    letI : IsIso a := ha
    letI : IsIso (b ≫ v) := h ▸ (inferInstance : IsIso (a ≫ u))
    exact IsIso.of_isIso_comp_right b v
  · intro hb
    letI : IsIso b := hb
    letI : IsIso (a ≫ u) := h.symm ▸ (inferInstance : IsIso (b ≫ v))
    exact IsIso.of_isIso_comp_right a u

end CodexAIGC.HodgeDeRhamCoefficientMate

#print axioms CodexAIGC.HodgeDeRhamCoefficientMate.tail
#print axioms CodexAIGC.HodgeDeRhamCoefficientMate.isIso_iff
