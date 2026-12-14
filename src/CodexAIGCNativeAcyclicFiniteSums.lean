import CodexAIGCNativeDerivedGlobalSectionsBiproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-! Prepared, unverified: finite sums of actually Γ-acyclic sheaves are
Γ-acyclic. This does not assert exactness of arbitrary sheaf products. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeGlobalSectionsAcyclic_finiteBiproduct
    {ι : Type} [Finite ι] (A : ι → ModuleSheaf R X)
    (hA : ∀ i, NativeGlobalSectionsAcyclic R X (A i)) :
    NativeGlobalSectionsAcyclic R X (⨁ A) := by
  intro n
  let D := nativeDerivedGlobalSections R X (n+1)
  have hz : IsZero (⨁ (D.obj ∘ A)) := by
    rw [IsZero.iff_id_eq_zero]
    apply biproduct.hom_ext'
    intro i
    exact (hA i n).eq_of_src _ _
  exact hz.of_iso (Functor.mapBiproduct D A)

end CodexAIGC.MixedHodge.NativeModuleSheaves
