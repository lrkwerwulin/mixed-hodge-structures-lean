import CodexAIGCConstantPresheafMonoidal
import CodexAIGCNativeModuleDerivedGlobalSections
import Mathlib.CategoryTheory.Sites.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-! The actual constant sheaf functor is strong monoidal and its true
right adjoint, native global sections, is lax monoidal. This constructs
ordinary section tensorators, not a derived cup-product comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory MonoidalCategory TopologicalSpace
namespace CodexAIGC.MixedHodge.NativeMonoidalSections
open NativeModuleSheaves
variable (R : Type) [CommRing R] (X : TopCat)

noncomputable instance nativeModuleSheafMonoidal :
    MonoidalCategory (ModuleSheaf R X) :=
  Sheaf.monoidalCategory (Opens.grothendieckTopology X) (ModuleCat R)

noncomputable instance nativeConstantSheafMonoidal :
    (constantSheaf (Opens.grothendieckTopology X) (ModuleCat R)).Monoidal := by
  dsimp only [constantSheaf]
  infer_instance

noncomputable instance nativeGlobalSectionsLaxMonoidal :
    (nativeGlobalSections R X).LaxMonoidal :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) (ModuleCat R)).rightAdjointLaxMonoidal

def nativeGlobalSectionsTensorator (A B : ModuleSheaf R X) :
    (nativeGlobalSections R X).obj A ⊗ (nativeGlobalSections R X).obj B ⟶
      (nativeGlobalSections R X).obj (A ⊗ B) :=
  Functor.LaxMonoidal.μ (nativeGlobalSections R X) A B

def nativeGlobalSectionsMonoidalUnit :
    𝟙_ (ModuleCat R) ⟶ (nativeGlobalSections R X).obj (𝟙_ (ModuleSheaf R X)) :=
  Functor.LaxMonoidal.ε (nativeGlobalSections R X)

lemma nativeGlobalSectionsTensorator_naturality
    {A B A' B' : ModuleSheaf R X} (f : A ⟶ A') (g : B ⟶ B') :
    ((nativeGlobalSections R X).map f ⊗ₘ (nativeGlobalSections R X).map g) ≫
      nativeGlobalSectionsTensorator R X A' B' =
    nativeGlobalSectionsTensorator R X A B ≫ (nativeGlobalSections R X).map (f ⊗ₘ g) :=
  Functor.LaxMonoidal.μ_natural (nativeGlobalSections R X) f g

lemma nativeGlobalSectionsTensorator_counit_formula (A B : ModuleSheaf R X) :
    nativeGlobalSectionsTensorator R X A B =
      (constantSheafΓAdj (Opens.grothendieckTopology X) (ModuleCat R)).homEquiv _ _
        (Functor.OplaxMonoidal.δ
          (constantSheaf (Opens.grothendieckTopology X) (ModuleCat R)) _ _ ≫
          ((constantSheafΓAdj (Opens.grothendieckTopology X) (ModuleCat R)).counit.app A ⊗ₘ
           (constantSheafΓAdj (Opens.grothendieckTopology X) (ModuleCat R)).counit.app B)) := rfl

end CodexAIGC.MixedHodge.NativeMonoidalSections
