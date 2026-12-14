import CodexAIGCHodgeDeRhamCoefficientMate
import CodexAIGCGodementOpenCoefficientMate
import CodexAIGCOrdinaryFieldCoefficientFinite
import CodexAIGCAnalyticManifoldLocalTopology

/-! The rational logarithmic comparison only uses the analytic SNC pair
and finite-dimensional ordinary cohomology of its complement. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace

namespace CodexAIGC.AnalyticLogCoefficientComparison

open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04

private abbrev σ := algebraMap ℚ ℂ
private theorem σ_flat : σ.Flat :=
  FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ)

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem godement_isIso_iff (n : ℤ) :
    IsIso (sourceLinearSheafHypercohomologyMate X.space σ σ_flat
      (hodgeDeRhamBetaUnderlying D σ) n) ↔
    IsIso (sourceLinearSheafHypercohomologyMate X.space σ σ_flat
      (HodgeDeRhamCoefficientMate.coefficientComparison D σ) n) := by
  let H := hypercohomologyComparisonFunctor X.space ℂ n
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℂ X.space)
  let a := logToPunctured D
  let b := puncturedToDerivedOpen D
  let c := godementToDerivedOpen D
  letI : QuasiIso a.hom := proposition_4_3_inclusion D
  letI : QuasiIso b.hom := puncturedToDerivedOpen_quasiIso D
  have ha : IsIso (H.map (a ≫ b)) := hypercohomologyComparisonFunctor_inverts X.space ℂ n
    (a ≫ b) (show W (a ≫ b) from (show QuasiIso (a.hom ≫ b.hom) from inferInstance))
  have hb : IsIso (H.map c) := hypercohomologyComparisonFunctor_inverts X.space ℂ n c
    (show W c from godementToDerivedOpen_quasiIso D)
  exact HodgeDeRhamCoefficientMate.isIso_iff D σ σ_flat n ha hb

theorem isIso_iff (n : ℤ) :
    IsIso (sourceLinearSheafHypercohomologyMate X.space σ σ_flat
      (hodgeDeRhamBetaUnderlying D σ) n) ↔
    IsIso (ordinaryCoefficientComparison (TopCat.of D.openComplement) σ σ_flat n) := by
  let a := (ModuleCat.extendScalars σ).map (godementOpenCohomologyIso ℚ D n).hom
  let b := (godementOpenCohomologyIso ℂ D n).hom
  let u := ordinaryCoefficientComparison (TopCat.of D.openComplement) σ σ_flat n
  let v := GodementOpenCoefficientMate.mate D σ σ_flat n
  have h : a ≫ u = v ≫ b := GodementOpenCoefficientMate.square D σ σ_flat n
  refine (godement_isIso_iff D n).trans ?_
  change IsIso v ↔ IsIso u
  calc
    _ ↔ IsIso (v ≫ b) := (isIso_comp_right_iff v b).symm
    _ ↔ IsIso (a ≫ u) := by rw [h]
    _ ↔ _ := isIso_comp_left_iff a u

theorem of_finite (n : ℤ)
    (finite : FiniteDimensional ℚ
      (ordinaryCohomology ℚ (TopCat.of D.openComplement) n)) :
    IsIso (sourceLinearSheafHypercohomologyMate X.space (algebraMap ℚ ℂ)
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K := ℚ))
      (hodgeDeRhamBetaUnderlying D (algebraMap ℚ ℂ)) n) := by
  let Y := openComplementManifold D
  letI : MetrizableSpace (TopCat.of D.openComplement) :=
    AnalyticManifoldLocalTopology.analytic_metrizable Y
  letI : Module.Finite ℚ (ordinaryCohomology ℚ (TopCat.of D.openComplement) n) := finite
  apply (isIso_iff D n).mpr
  exact OrdinaryFieldCoefficientFinite.ordinary ℚ ℂ (TopCat.of D.openComplement)
    (AnalyticManifoldLocalTopology.analytic_locallyContractible Y) σ_flat n

end CodexAIGC.AnalyticLogCoefficientComparison

#print axioms CodexAIGC.AnalyticLogCoefficientComparison.isIso_iff
#print axioms CodexAIGC.AnalyticLogCoefficientComparison.of_finite
