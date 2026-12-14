import CodexAIGCNativeObjectDerivedAdditivity
import CodexAIGCNativeObjectAcyclicDimensionShift
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-! Prepared, unverified: additivity of actual object right-derived Γ and
finite-biproduct stability of Γ-acyclicity, including cone term applications. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeGlobalSectionsAcyclic_biprod (S T : ModuleSheaf R X)
    (hS : NativeGlobalSectionsAcyclic R X S)
    (hT : NativeGlobalSectionsAcyclic R X T) :
    NativeGlobalSectionsAcyclic R X (S ⊞ T) := by
  intro n
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts
    (nativeDerivedGlobalSections R X (n+1))
  have hz : IsZero (((nativeDerivedGlobalSections R X (n+1)).obj S) ⊞
      ((nativeDerivedGlobalSections R X (n+1)).obj T)) :=
    (biprod_isZero_iff _ _).mpr ⟨hS n, hT n⟩
  exact hz.of_iso (Functor.mapBiprod (nativeDerivedGlobalSections R X (n+1)) S T)

end CodexAIGC.MixedHodge.NativeModuleSheaves
