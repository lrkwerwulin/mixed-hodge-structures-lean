import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Functor

/-! The genuine constant-presheaf functor is strong monoidal for the
pointwise tensor structure. Its tensorator is the identity on every value. -/
noncomputable section
open CategoryTheory MonoidalCategory
namespace CodexAIGC.MixedHodge.NativeMonoidalSections
universe u v w z
variable (C : Type u) [Category.{v} C] (D : Type w) [Category.{z} D]
  [MonoidalCategory D]

def constantPresheafCoreMonoidal :
    (Functor.const C : D ⥤ (C ⥤ D)).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp [Functor.const])
  μIso_hom_natural_left f X := by ext U; simp [Functor.const]
  μIso_hom_natural_right X f := by ext U; simp [Functor.const]
  associativity X Y Z := by ext U; simp [Functor.const]
  left_unitality X := by ext U; simp [Functor.const]
  right_unitality X := by ext U; simp [Functor.const]

noncomputable instance constantPresheafMonoidal :
    (Functor.const C : D ⥤ (C ⥤ D)).Monoidal :=
  (constantPresheafCoreMonoidal C D).toMonoidal

lemma constantPresheaf_tensorator_app (X Y : D) (U : C) :
    (Functor.LaxMonoidal.μ (Functor.const C : D ⥤ (C ⥤ D)) X Y).app U =
      𝟙 (X ⊗ Y) := rfl

lemma constantPresheaf_unit_app (U : C) :
    (Functor.LaxMonoidal.ε (Functor.const C : D ⥤ (C ⥤ D))).app U =
      𝟙 (𝟙_ D) := rfl

end CodexAIGC.MixedHodge.NativeMonoidalSections
