import CodexAIGCFinitePureGradedAbelian
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
universe u v
namespace CodexAIGC.MixedHodge
open CategoryTheory

namespace FinitePureGrothendieckGroup
abbrev Free := FreeAbelianGroup FinitePureGradedCat.{u}

/-- Precisely the generators of the isomorphism and actual short-exact relations. -/
inductive Relation : Free.{u} → Prop
  | iso {X Y : FinitePureGradedCat.{u}} (e : X ≅ Y) :
      Relation (FreeAbelianGroup.of X - FreeAbelianGroup.of Y)
  | shortExact {X Y Z : FinitePureGradedCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
      (h : FinitePureGradedCat.ShortExactData f g) :
      Relation (FreeAbelianGroup.of Y - FreeAbelianGroup.of X - FreeAbelianGroup.of Z)

def relations : AddSubgroup Free.{u} := AddSubgroup.closure {x | Relation x}
end FinitePureGrothendieckGroup

/-- Free abelian group on actual finite rational puregraded families modulo actual iso/SES relations. -/
abbrev FinitePureGrothendieckGroup := FinitePureGrothendieckGroup.Free.{u} ⧸ FinitePureGrothendieckGroup.relations

namespace FinitePureGrothendieckGroup

def objectClass (X : FinitePureGradedCat.{u}) : FinitePureGrothendieckGroup.{u} :=
  QuotientAddGroup.mk' relations (FreeAbelianGroup.of X)

theorem relation_zero {r : Free.{u}} (hr : Relation r) :
    QuotientAddGroup.mk' relations r = 0 :=
  (QuotientAddGroup.eq_zero_iff r).mpr (AddSubgroup.subset_closure hr)

theorem objectClass_iso {X Y : FinitePureGradedCat.{u}} (e : X ≅ Y) : objectClass X = objectClass Y := by
  apply sub_eq_zero.mp
  exact (map_sub (QuotientAddGroup.mk' relations) _ _).symm.trans (relation_zero (.iso e))

theorem objectClass_shortExact {X Y Z : FinitePureGradedCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : FinitePureGradedCat.ShortExactData f g) : objectClass Y = objectClass X + objectClass Z := by
  have he := relation_zero (.shortExact f g h)
  simp only [map_sub] at he
  change objectClass Y-objectClass X-objectClass Z=0 at he
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact he)

/-- Data of an additive invariant on actual objects, respecting exactly the presenting relations. -/
structure AdditiveInvariant (A : Type v) [AddCommGroup A] where
  value : FinitePureGradedCat.{u} → A
  iso : ∀ {X Y}, (X ≅ Y) → value X=value Y
  shortExact : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), FinitePureGradedCat.ShortExactData f g →
    value Y=value X+value Z

variable {A : Type v} [AddCommGroup A]

private theorem relations_le_ker (a : AdditiveInvariant.{u} A) :
    relations ≤ (FreeAbelianGroup.lift a.value).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro r hr
  change FreeAbelianGroup.lift a.value r=0
  cases hr with
  | iso e => simp only [map_sub,FreeAbelianGroup.lift_apply_of,a.iso e,sub_self]
  | shortExact f g h =>
    simp only [map_sub,FreeAbelianGroup.lift_apply_of,a.shortExact f g h,add_sub_cancel_left,sub_self]

/-- Universal descent of an additive invariant through actual iso/short-exact relations. -/
def lift (a : AdditiveInvariant.{u} A) : FinitePureGrothendieckGroup.{u} →+ A :=
  QuotientAddGroup.lift relations (FreeAbelianGroup.lift a.value) (relations_le_ker a)

@[simp] theorem lift_objectClass (a : AdditiveInvariant.{u} A) (X : FinitePureGradedCat.{u}) :
    lift a (objectClass X)=a.value X := by
  exact (QuotientAddGroup.lift_mk _ _ _).trans (FreeAbelianGroup.lift_apply_of _ _)

theorem lift_unique (a : AdditiveInvariant.{u} A) (f : FinitePureGrothendieckGroup.{u} →+ A)
    (hf : ∀ X, f (objectClass X)=a.value X) : f=lift a := by
  have he : f.comp (QuotientAddGroup.mk' relations) =
      (lift a).comp (QuotientAddGroup.mk' relations) := by
    apply FreeAbelianGroup.lift_ext
    intro X
    exact (hf X).trans (lift_objectClass a X).symm
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact DFunLike.congr_fun he y

end FinitePureGrothendieckGroup
end CodexAIGC.MixedHodge


