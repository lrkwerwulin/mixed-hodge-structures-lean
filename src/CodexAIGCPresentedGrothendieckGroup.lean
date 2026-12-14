import Mathlib.CategoryTheory.Iso
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The common presentation of Grothendieck groups: actual categorical
isomorphisms and a specified predicate on pairs of composable arrows.
The specializations below use proved exactness of the underlying modules.
This construction does not assume that the predicate defines an exact category. -/
noncomputable section
universe u v w
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable (C : Type u) [Category.{v} C]
  (E : ∀ {X Y Z : C}, (X ⟶ Y) → (Y ⟶ Z) → Prop)

namespace PresentedGrothendieckGroup
abbrev Free := FreeAbelianGroup C

inductive Relation : Free C → Prop
  | iso {X Y : C} (e : X ≅ Y) :
      Relation (FreeAbelianGroup.of X - FreeAbelianGroup.of Y)
  | shortExact {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : E f g) :
      Relation (FreeAbelianGroup.of Y - FreeAbelianGroup.of X - FreeAbelianGroup.of Z)

def relations : AddSubgroup (Free C) := AddSubgroup.closure {x | Relation C E x}
end PresentedGrothendieckGroup

abbrev PresentedGrothendieckGroup :=
  PresentedGrothendieckGroup.Free C ⧸ PresentedGrothendieckGroup.relations C E

namespace PresentedGrothendieckGroup
def objectClass (X : C) : PresentedGrothendieckGroup C E :=
  QuotientAddGroup.mk' (relations C E) (FreeAbelianGroup.of X)

theorem relation_zero {r : Free C} (hr : Relation C E r) :
    QuotientAddGroup.mk' (relations C E) r = 0 :=
  (QuotientAddGroup.eq_zero_iff r).mpr (AddSubgroup.subset_closure hr)

theorem objectClass_iso {X Y : C} (e : X ≅ Y) :
    objectClass C E X = objectClass C E Y := by
  apply sub_eq_zero.mp
  exact (map_sub (QuotientAddGroup.mk' (relations C E)) _ _).symm.trans
    (relation_zero C E (.iso e))

theorem objectClass_shortExact {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : E f g) :
    objectClass C E Y = objectClass C E X + objectClass C E Z := by
  have he := relation_zero C E (.shortExact f g h)
  simp only [map_sub] at he
  change objectClass C E Y - objectClass C E X - objectClass C E Z = 0 at he
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact he)

structure AdditiveInvariant (A : Type w) [AddCommGroup A] where
  value : C → A
  iso : ∀ {X Y}, (X ≅ Y) → value X = value Y
  shortExact : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z),
    E f g → value Y = value X + value Z

variable {A : Type w} [AddCommGroup A]

private theorem relations_le_ker (a : AdditiveInvariant C E A) :
    relations C E ≤ (FreeAbelianGroup.lift a.value).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro r hr
  change FreeAbelianGroup.lift a.value r = 0
  cases hr with
  | iso e => simp only [map_sub, FreeAbelianGroup.lift_apply_of, a.iso e, sub_self]
  | shortExact f g h =>
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, a.shortExact f g h,
      add_sub_cancel_left, sub_self]

def lift (a : AdditiveInvariant C E A) : PresentedGrothendieckGroup C E →+ A :=
  QuotientAddGroup.lift (relations C E) (FreeAbelianGroup.lift a.value)
    (relations_le_ker C E a)

@[simp] theorem lift_objectClass (a : AdditiveInvariant C E A) (X : C) :
    lift C E a (objectClass C E X) = a.value X := by
  exact (QuotientAddGroup.lift_mk _ _ _).trans (FreeAbelianGroup.lift_apply_of _ _)

theorem hom_ext (f g : PresentedGrothendieckGroup C E →+ A)
    (h : ∀ X, f (objectClass C E X) = g (objectClass C E X)) : f = g := by
  have he : f.comp (QuotientAddGroup.mk' (relations C E)) =
      g.comp (QuotientAddGroup.mk' (relations C E)) := by
    apply FreeAbelianGroup.lift_ext
    exact h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact DFunLike.congr_fun he y

theorem lift_unique (a : AdditiveInvariant C E A)
    (f : PresentedGrothendieckGroup C E →+ A)
    (hf : ∀ X, f (objectClass C E X) = a.value X) : f = lift C E a :=
  hom_ext C E _ _ (fun X => (hf X).trans (lift_objectClass C E a X).symm)

end PresentedGrothendieckGroup
end CodexAIGC.MixedHodge
