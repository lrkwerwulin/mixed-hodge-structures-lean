import CodexAIGCCh04DivisorialLogCore
import CodexAIGCDivisorialImageComparisons

noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafFilteredComplexData

theorem first_directImage_integer {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    Nonempty (divisorialCharacteristic D ≅
      ((HomologicalComplex.homologyFunctor (ModuleSheaf ℤ X.space) (.up ℤ) 1).obj
        (godementDirectImageConstant ℤ D))) := CodexAIGC.DivisorialImageComparisons.integer D

theorem exponentialComplex_cohomology {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) (q : ℤ) :
    Nonempty (
      ((HomologicalComplex.homologyFunctor (ModuleSheaf ℤ X.space) (.up ℤ) q).obj
        (exponentialComplex D)) ≅
      ((HomologicalComplex.homologyFunctor (ModuleSheaf ℤ X.space) (.up ℤ) q).obj
        (canonicalSubcomplex (godementDirectImageConstant ℤ D) 1 : Complex ℤ X.space))) :=
  CodexAIGC.DivisorialImageComparisons.exponential D q

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.first_directImage_integer
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.exponentialComplex_cohomology
