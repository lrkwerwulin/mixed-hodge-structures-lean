import CodexAIGCNativeBoundedBelowReplacementChainMaps
import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-! Prepared and unverified: the actual cone of a chosen replacement map
is a genuine bounded-below K-injective complex. These properties are derived
from actual degreewise injectives and the finite biproduct cone formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

abbrev nativeReplacementCone
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :=
  CochainComplex.mappingCone (nativeReplacementChainMap R X f)

instance nativeReplacementCone_degree_injective
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) (n : ℤ) :
    Injective ((nativeReplacementCone R X f).X n) := by
  let e := HomologicalComplex.homotopyCofiber.XIsoBiprod
    (nativeReplacementChainMap R X f) n (n+1) rfl
  exact Injective.of_iso e.symm inferInstance

instance nativeReplacementCone_isStrictlyGE
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    (nativeReplacementCone R X f).IsStrictlyGE
      (min (nativePlusLowerBound R X K - 2) (nativePlusLowerBound R X L - 1)) :=
  CochainComplex.isStrictlyGE_mappingCone (nativeReplacementChainMap R X f)
    (nativePlusLowerBound R X K - 1) (nativePlusLowerBound R X L - 1)
    (min (nativePlusLowerBound R X K - 2) (nativePlusLowerBound R X L - 1))
    (by omega) (min_le_right _ _)

instance nativeReplacementCone_isKInjective
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    (nativeReplacementCone R X f).IsKInjective :=
  CochainComplex.isKInjective_of_injective _
    (min (nativePlusLowerBound R X K - 2) (nativePlusLowerBound R X L - 1))

end CodexAIGC.MixedHodge.NativeModuleSheaves