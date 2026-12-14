import CodexAIGCKoszulTopCoefficientClasses
import CodexAIGCLogWeightStepSectionNormalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open scoped BigOperators

namespace CodexAIGC.KoszulTopSectionNormalization

open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  KoszulTopComplexCycle KoszulTopCoefficientClasses LogWeightPresheafComplex

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- The original defining pure-section formula for a weight factor.
It refers to the actual scalar unit and actual ambient inclusion only. -/
def PureFormula (p : ℕ)
    (f : sourceComplex D p ⟶
      (logWeightSubcomplex D (p : ℤ) : CochainComplex (ModuleSheaf ℂ X.space) ℤ)) : Prop :=
  ∀ (V : Opens X.space) (y : Fin p → DivisorialGroupRationalRaw D V),
    ((f.f (p : ℤ) ≫ (logWeightSubcomplex D (p : ℤ)).arrow.f (p : ℤ) ≫
      (logarithmicTermIso D p).hom).hom.app (op V)) (extendedSection D p V y) =
      (logSectionUnit D p).app (op V)
        (koszulPhiValue D p p V (fun _ => 1) y)

variable {D} {x : X.space} (c : AdaptedChart D.component x) (m : ℕ)
  (f : sourceComplex D (m+1) ⟶
    (logWeightSubcomplex D ((m+1 : ℕ) : ℤ) : CochainComplex (ModuleSheaf ℂ X.space) ℤ))
  (hf : PureFormula D (m+1) f)

include hf

/-- The same formula on the actual finite sum, with period coefficients
and the original face enumeration retained exactly. -/
theorem sectionSum_ambient (V : Opens X.space)
    (hV : (V : Set X.space) ⊆ c.chart.val.source)
    (a : ↥(AdaptedChartActiveComponents.activeFaces c (m+1)) → ℂ) :
    ((f.f ((m+1 : ℕ) : ℤ) ≫
      (logWeightSubcomplex D ((m+1 : ℕ) : ℤ)).arrow.f ((m+1 : ℕ) : ℤ) ≫
      (logarithmicTermIso D (m+1)).hom).hom.app (op V))
        (sectionSum c V hV m a) =
      (logSectionUnit D (m+1)).app (op V)
        (KoszulDiagonalSectionGenerators.combination c V hV m
          (DiagonalActiveFaceCoefficients.lift c a)) := by
  change _ = (logSectionUnit D (m+1)).app (op V)
    (∑ K, (MixedHodge.TateComplexLattice.periodBase ^ ((m+1 : ℕ) : ℤ) *
      DiagonalActiveFaceCoefficients.extend c a K) •
        koszulPhiValue D (m+1) (m+1) V (fun _ => 1) (branchTuple c V hV m K))
  rw [sectionSum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro K _
  rw [map_smul, map_smul, hf V (branchTuple c V hV m K)]

theorem sectionSum_eq_weighted (hm : ClosedUnderDerivative D ((m+1 : ℕ) : ℤ))
    (V : Opens X.space) (hV : (V : Set X.space) ⊆ c.chart.val.source)
    (a : ↥(AdaptedChartActiveComponents.activeFaces c (m+1)) → ℂ)
    (b : logWeightSubmodule D V (m+1) ((m+1 : ℕ) : ℤ))
    (hb : b.val = KoszulDiagonalSectionGenerators.combination c V hV m
      (DiagonalActiveFaceCoefficients.lift c a)) :
    ((f.f ((m+1 : ℕ) : ℤ)).hom.app (op V)) (sectionSum c V hV m a) =
      LogWeightStepSectionNormalization.section D ((m+1 : ℕ) : ℤ) hm (m+1) V b := by
  let A := (logWeightSubcomplex D ((m+1 : ℕ) : ℤ)).arrow.f ((m+1 : ℕ) : ℤ) ≫
    (logarithmicTermIso D (m+1)).hom
  let E := sheafToPresheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ) ⋙
    (evaluation (Opens X.space)ᵒᵖ (ModuleCat ℂ)).obj (op V)
  letI : Mono ((logWeightSubcomplex D ((m+1 : ℕ) : ℤ)).arrow.f ((m+1 : ℕ) : ℤ)) :=
    inferInstanceAs (Mono ((HomologicalComplex.eval (ModuleSheaf ℂ X.space) (.up ℤ)
      ((m+1 : ℕ) : ℤ)).map (logWeightSubcomplex D ((m+1 : ℕ) : ℤ)).arrow))
  letI : Mono A := by dsimp only [A]; infer_instance
  letI : Mono (E.map A) := E.map_mono A
  apply (ModuleCat.mono_iff_injective (E.map A)).1 (by infer_instance)
  change ((f.f ((m+1 : ℕ) : ℤ) ≫ A).hom.app (op V))
      (sectionSum c V hV m a) =
    ((logarithmicTermIso D (m+1)).hom.hom.app (op V))
      (((logWeightSubcomplex D ((m+1 : ℕ) : ℤ)).arrow.f ((m+1 : ℕ) : ℤ)).hom.app (op V)
        (LogWeightStepSectionNormalization.section D ((m+1 : ℕ) : ℤ) hm (m+1) V b))
  rw [sectionSum_ambient c m f hf, LogWeightStepSectionNormalization.section_ambient, hb]

end CodexAIGC.KoszulTopSectionNormalization

#print axioms CodexAIGC.KoszulTopSectionNormalization.sectionSum_ambient
#print axioms CodexAIGC.KoszulTopSectionNormalization.sectionSum_eq_weighted
