import CodexAIGCFirstDirectImageInteger
import CodexAIGCExponentialComplexCohomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.DivisorialImageComparisons

open CategoryTheory TopologicalSpace
  MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
  MixedHodge.PetersSteenbrink.Ch04

/-- The integer degree-one comparison, in the original homology functor form. -/
theorem integer {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    Nonempty (divisorialCharacteristic D ≅
      ((HomologicalComplex.homologyFunctor (ModuleSheaf ℤ X.space) (.up ℤ) 1).obj
        (godementDirectImageConstant ℤ D))) :=
  ⟨FirstDirectImageInteger.iso D⟩

/-- Cohomology of the original exponential complex, with the prescribed
canonical truncation on the actual integral direct-image complex. -/
theorem exponential {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (q : ℤ) :
    Nonempty (
      ((HomologicalComplex.homologyFunctor (ModuleSheaf ℤ X.space) (.up ℤ) q).obj
        (exponentialComplex D)) ≅
      ((HomologicalComplex.homologyFunctor (ModuleSheaf ℤ X.space) (.up ℤ) q).obj
        (canonicalSubcomplex (godementDirectImageConstant ℤ D) 1 : Complex ℤ X.space))) :=
  ExponentialComplexCohomology.compare D (integer D) q

#print axioms integer
#print axioms exponential

end CodexAIGC.DivisorialImageComparisons
