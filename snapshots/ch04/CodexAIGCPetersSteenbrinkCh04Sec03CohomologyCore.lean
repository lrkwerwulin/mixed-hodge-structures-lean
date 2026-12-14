import CodexAIGCPetersSteenbrinkCh04Sec03MixedHodgeComplexes
import CodexAIGCHypercohomologyWeight
import CodexAIGCSheafFilteredQuasiIsoDetection
import CodexAIGCFieldMixedGrothendieckGroup
import CodexAIGCCoefficientPureGrothendieckRing
import CodexAIGCFieldMixedMapTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData NativeSheafCoefficients Comparison

def forgetWeightedPlusFunctor {R : Type} [CommRing R] {T : TopCat} :
    BoundedFiltered R T ⥤ CochainComplex.Plus (ModuleSheaf R T) where
  obj C := C.toPlus
  map g := ⟨g.chainMap⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl

theorem forgetWeightedPlusFunctor_quasiIso {R : Type} [CommRing R] {T : TopCat}
    {C E : BoundedFiltered R T} (g : C ⟶ E) (hg : FilteredQuasiIso R T g) :
    QuasiIso ((forgetWeightedPlusFunctor (R := R) (T := T)).map g).hom := by
  exact CodexAIGC.SheafFilteredQuasiIsoDetection.quasiIso_of_graded R T g hg

def hodgeDeRhamBetaUnderlying {R : Type} [CommRing R] {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (f : R →+* ℂ) :
    SourceLinearSheafComparison X.space f (godementDirectImagePlus R D) (logarithmicPlus D) :=
  (hodgeDeRhamBeta D f).map forgetWeightedPlusFunctor
    (fun g hg => forgetWeightedPlusFunctor_quasiIso g hg)

def logSingleFiltered {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    SingleFilteredSheafComplex (X := X.space) where
  source := logarithmicPlus D
  hodge := logHodge D

abbrev RationalHypercohomology {U : SmoothVariety} (C : GoodCompactification U) (k : ℤ) :=
  hypercohomology ℚ C.ambient.analytic.space (godementDirectImagePlus ℚ C.divisor.analytic) k

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
