import CodexAIGCDiagonalCycleBasisCriterion
import CodexAIGCKoszulTopSectionNormalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.KoszulDiagonalCycleTransport

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  LogWeightPresheafComplex KoszulTopComplexCycle KoszulTopCoefficientClasses
  HomologyCycleClassNormalization DiagonalHomologyLinearAlgebra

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

abbrev projected := f ≫ (logWeight D).gradedProjection ((m+1 : ℕ) : ℤ)

def gradeSCIso :=
  (HomologicalComplex.shortComplexFunctor' (ModuleCat ℂ) (.up ℤ)
    (((m+1 : ℕ) : ℤ)-1) ((m+1 : ℕ) : ℤ) (((m+1 : ℕ) : ℤ)+1)).mapIso
      (LogWeightDiagonalStalkIso.iso D m h₀ h₁ hW x)

/-- This map uses the actual source unit cycles, actual projected chain map,
and the inverse of the actual raw-to-grade stalk comparison. -/
def cycles : DiagonalCycleBasisCriterion.Coeff m c →ₗ[ℂ]
    (LogWeightDiagonalStalkIso.rawSC D m h₀ h₁ hW x).g.hom.ker :=
  (cyclesEquiv (gradeSCIso D m h₀ h₁ hW x).symm).toLinearMap.comp
    ((mapCycleLinear (adjacentMap D (m+1) (projected D m f) x)).comp
      (cycleMap c V hx hV m))

theorem transport_targetMap (a : DiagonalCycleBasisCriterion.Coeff m c) :
    ShortComplex.homologyMap (gradeSCIso D m h₀ h₁ hW x).inv
      (targetMap c V hx hV m (projected D m f) a) =
        cycleClass _ (cycles D m h₀ h₁ hW x c V hx hV f a) := by
  rw [targetMap_eq_cycleClass]
  exact cycleClass_naturality (gradeSCIso D m h₀ h₁ hW x).inv _

theorem targetMap_bijective
    (hnorm : DiagonalCycleBasisCriterion.Normalizes D m h₀ h₁ hW x c
      (cycles D m h₀ h₁ hW x c V hx hV f)) :
    Function.Bijective (targetMap c V hx hV m (projected D m f)) := by
  have hF := DiagonalCycleBasisCriterion.bijective D m h₀ h₁ hW x c V hx hV
    (cycles D m h₀ h₁ hW x c V hx hV f) hnorm
  have hCL := LogWeightDiagonalStalkIso.cycleLinear_bijective D m h₀ h₁ hW x
  let J := ShortComplex.homologyMap (gradeSCIso D m h₀ h₁ hW x).inv
  have hJ : Function.Bijective J :=
    (ShortComplex.homologyMapIso (gradeSCIso D m h₀ h₁ hW x).symm).toLinearEquiv.bijective
  have hcomp : Function.Bijective (fun a => J (targetMap c V hx hV m (projected D m f) a)) := by
    have heq : (fun a => J (targetMap c V hx hV m (projected D m f) a)) =
        fun a => cycleLinear _ (cycles D m h₀ h₁ hW x c V hx hV f a) :=
      funext (transport_targetMap D m h₀ h₁ hW x c V hx hV f)
    rw [heq]
    exact hCL.comp hF
  constructor
  · intro a b hab
    exact hcomp.injective (congrArg J hab)
  · intro w
    obtain ⟨a,ha⟩ := hcomp.surjective (J w)
    exact ⟨a,hJ.injective ha⟩

/-- The actual source rank and a normalized actual coefficient map prove
bijectivity of the same actual induced top homology map. -/
theorem homologyMap_bijective
    (hnorm : DiagonalCycleBasisCriterion.Normalizes D m h₀ h₁ hW x c
      (cycles D m h₀ h₁ hW x c V hx hV f)) :
    Function.Bijective (ShortComplex.homologyMap
      (adjacentMap D (m+1) (projected D m f) x)) := by
  letI := sc_finite D (m+1) x
  have hdim : Module.finrank ℂ (DiagonalCycleBasisCriterion.Coeff m c) =
      Module.finrank ℂ (sourceSC (D := D) (x := x) m).homology := by
    calc
      _ = Fintype.card ↥(AdaptedChartActiveComponents.activeFaces c (m+1)) :=
        Module.finrank_fintype_fun_eq_card ℂ
      _ = (AdaptedChartActiveComponents.activeFaces c (m+1)).card := Fintype.card_coe _
      _ = _ := (sc_finrank_activeFaces D (m+1) x c).symm
  exact bijective_of_finite_source
    (ShortComplex.homologyMap (adjacentMap D (m+1) (projected D m f) x)).hom
    (sourceMap c V hx hV m) hdim
    (targetMap_bijective D m h₀ h₁ hW x c V hx hV f hnorm)

end CodexAIGC.KoszulDiagonalCycleTransport

#print axioms CodexAIGC.KoszulDiagonalCycleTransport.transport_targetMap
#print axioms CodexAIGC.KoszulDiagonalCycleTransport.targetMap_bijective
#print axioms CodexAIGC.KoszulDiagonalCycleTransport.homologyMap_bijective
