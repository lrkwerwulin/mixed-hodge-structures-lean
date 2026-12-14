import CodexAIGCNativeModuleSheafResolutions
import Mathlib.CategoryTheory.Sites.GlobalSections
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! Actual right-derived global sections of native module-valued sheaf
objects, computed by genuine injective resolutions. Complex-level RΓ and
filtered mixed Hodge compatibility are separate pending constructions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits TopologicalSpace
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeGlobalSections : ModuleSheaf R X ⥤ ModuleCat.{u} R :=
  CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)

instance : (nativeGlobalSections R X).IsRightAdjoint :=
  inferInstanceAs ((CategoryTheory.Sheaf.Γ
    (Opens.grothendieckTopology X) (ModuleCat.{u} R)).IsRightAdjoint)

instance : (nativeGlobalSections R X).Additive :=
  Functor.additive_of_preserves_binary_products _

def nativeDerivedGlobalSections (n : ℕ) : ModuleSheaf R X ⥤ ModuleCat.{u} R :=
  (nativeGlobalSections R X).rightDerived n

def nativeGlobalResolutionComplex (S : ModuleSheaf R X) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  ((nativeGlobalSections R X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (nativeInjectiveResolution R X S).cocomplex

def nativeDerivedGlobalSectionsComputedIso (S : ModuleSheaf R X) (n : ℕ) :
    (nativeDerivedGlobalSections R X n).obj S ≅
      (nativeGlobalResolutionComplex R X S).homology n :=
  (nativeInjectiveResolution R X S).isoRightDerivedObj (nativeGlobalSections R X) n

def nativeDerivedGlobalSectionsZeroIso :
    nativeDerivedGlobalSections R X 0 ≅ nativeGlobalSections R X :=
  (nativeGlobalSections R X).rightDerivedZeroIsoSelf

theorem nativeHigherGlobalSections_injective (S : ModuleSheaf R X)
    [Injective S] (n : ℕ) :
    IsZero ((nativeDerivedGlobalSections R X (n+1)).obj S) :=
  (nativeGlobalSections R X).isZero_rightDerived_obj_injective_succ n S

end CodexAIGC.MixedHodge.NativeModuleSheaves
