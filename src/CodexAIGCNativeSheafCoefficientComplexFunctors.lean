import CodexAIGCNativeSheafCoefficientFunctors
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! Prepared: actual coefficient functors and their genuine unit/counit on
whole native sheaf complexes. No scalar/hypercohomology comparison is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

instance extend_isLeftAdjoint : (extend X f).IsLeftAdjoint := (adjunction X f).isLeftAdjoint
instance restrict_isRightAdjoint : (restrict X f).IsRightAdjoint := (adjunction X f).isRightAdjoint

instance extend_additive : (extend X f).Additive := by
  letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts (extend X f)
  exact Functor.additive_of_preservesBinaryBiproducts (extend X f)

instance restrict_additive : (restrict X f).Additive :=
  Functor.additive_of_preserves_binary_products (restrict X f)

def extendComplex : CochainComplex (NativeModuleSheaves.ModuleSheaf R X) ℤ ⥤
    CochainComplex (NativeModuleSheaves.ModuleSheaf S X) ℤ :=
  (extend X f).mapHomologicalComplex (ComplexShape.up ℤ)

def restrictComplex : CochainComplex (NativeModuleSheaves.ModuleSheaf S X) ℤ ⥤
    CochainComplex (NativeModuleSheaves.ModuleSheaf R X) ℤ :=
  (restrict X f).mapHomologicalComplex (ComplexShape.up ℤ)

def complexCounit (C : CochainComplex (NativeModuleSheaves.ModuleSheaf S X) ℤ) :
    (extendComplex X f).obj ((restrictComplex X f).obj C) ⟶ C where
  f n := counit X f (C.X n)
  comm' i j _ := (counit_naturality X f (C.d i j)).symm

def complexUnit (C : CochainComplex (NativeModuleSheaves.ModuleSheaf R X) ℤ) :
    C ⟶ (restrictComplex X f).obj ((extendComplex X f).obj C) where
  f n := unit X f (C.X n)
  comm' i j _ := (unit_naturality X f (C.d i j)).symm

end CodexAIGC.MixedHodge.NativeSheafCoefficients