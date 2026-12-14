import CodexAIGCHodgeAdditivity
import CodexAIGCMixedTensorHodgeNumbers
import CodexAIGCMixedClosedCategory
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The rational mixed Hodge Grothendieck group, with actual iso and short-exact relations.
This is algebraic infrastructure, not a geometric Hodge-complex K0 comparison. -/
noncomputable section
universe u v
namespace CodexAIGC.MixedHodge
open CategoryTheory

namespace MixedHodgeCat
/-- Short exactness refers to the actual underlying rational maps. -/
structure ShortExactData {X Y Z : MixedHodgeCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  injective : Function.Injective f.linear
  exact : Function.Exact f.linear g.linear
  surjective : Function.Surjective g.linear

theorem hodgeNumber_iso {X Y : MixedHodgeCat.{u}} (e : X ≅ Y) (p q : ℤ) :
    X.hodge.hodgeNumber p q = Y.hodge.hodgeNumber p q := by
  have hi := linear_injective_of_mono e.hom
  have hs := linear_surjective_of_epi e.hom
  let f := e.hom.graded (p+q)
  let a := f.componentLinear p q
  have ha : Function.Bijective a :=
    ⟨f.componentLinear_injective (e.hom.gradedLinear_injective hi (p+q)) p q,
      f.componentLinear_surjective (e.hom.gradedLinear_surjective hs (p+q)) p q⟩
  exact (LinearEquiv.ofBijective a ha).finrank_eq

theorem hodgeEulerPolynomial_iso {X Y : MixedHodgeCat.{u}} (e : X ≅ Y) :
    X.hodge.hodgeEulerPolynomial = Y.hodge.hodgeEulerPolynomial := by
  apply Finsupp.ext
  rintro ⟨p,q⟩
  rw [X.hodge.hodgeEulerPolynomial_apply,Y.hodge.hodgeEulerPolynomial_apply,hodgeNumber_iso e p q]
end MixedHodgeCat

namespace MixedGrothendieckGroup
abbrev Free := FreeAbelianGroup MixedHodgeCat.{u}

/-- Precisely the generators of the isomorphism and actual short-exact relations. -/
inductive Relation : Free.{u} → Prop
  | iso {X Y : MixedHodgeCat.{u}} (e : X ≅ Y) :
      Relation (FreeAbelianGroup.of X - FreeAbelianGroup.of Y)
  | shortExact {X Y Z : MixedHodgeCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
      (h : MixedHodgeCat.ShortExactData f g) :
      Relation (FreeAbelianGroup.of Y - FreeAbelianGroup.of X - FreeAbelianGroup.of Z)

def relations : AddSubgroup Free.{u} := AddSubgroup.closure {x | Relation x}
end MixedGrothendieckGroup

/-- Free abelian group on actual rational mixed Hodge objects modulo actual iso/SES relations. -/
abbrev MixedGrothendieckGroup := MixedGrothendieckGroup.Free.{u} ⧸ MixedGrothendieckGroup.relations

namespace MixedGrothendieckGroup

def objectClass (X : MixedHodgeCat.{u}) : MixedGrothendieckGroup.{u} :=
  QuotientAddGroup.mk' relations (FreeAbelianGroup.of X)

theorem relation_zero {r : Free.{u}} (hr : Relation r) :
    QuotientAddGroup.mk' relations r = 0 :=
  (QuotientAddGroup.eq_zero_iff r).mpr (AddSubgroup.subset_closure hr)

theorem objectClass_iso {X Y : MixedHodgeCat.{u}} (e : X ≅ Y) : objectClass X = objectClass Y := by
  apply sub_eq_zero.mp
  exact (map_sub (QuotientAddGroup.mk' relations) _ _).symm.trans (relation_zero (.iso e))

theorem objectClass_shortExact {X Y Z : MixedHodgeCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : MixedHodgeCat.ShortExactData f g) : objectClass Y = objectClass X + objectClass Z := by
  have he := relation_zero (.shortExact f g h)
  simp only [map_sub] at he
  change objectClass Y-objectClass X-objectClass Z=0 at he
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact he)

/-- Data of an additive invariant on actual objects, respecting exactly the presenting relations. -/
structure AdditiveInvariant (A : Type v) [AddCommGroup A] where
  value : MixedHodgeCat.{u} → A
  iso : ∀ {X Y}, (X ≅ Y) → value X=value Y
  shortExact : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), MixedHodgeCat.ShortExactData f g →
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
def lift (a : AdditiveInvariant.{u} A) : MixedGrothendieckGroup.{u} →+ A :=
  QuotientAddGroup.lift relations (FreeAbelianGroup.lift a.value) (relations_le_ker a)

@[simp] theorem lift_objectClass (a : AdditiveInvariant.{u} A) (X : MixedHodgeCat.{u}) :
    lift a (objectClass X)=a.value X := by
  exact (QuotientAddGroup.lift_mk _ _ _).trans (FreeAbelianGroup.lift_apply_of _ _)

theorem lift_unique (a : AdditiveInvariant.{u} A) (f : MixedGrothendieckGroup.{u} →+ A)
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

/-- The genuine Hodge polynomial is an additive invariant, by the actual graded exactness theorem. -/
def hodgePolynomialInvariant : AdditiveInvariant.{u} (AddMonoidAlgebra ℤ (ℤ × ℤ)) where
  value X := X.hodge.hodgeEulerPolynomial
  iso := MixedHodgeCat.hodgeEulerPolynomial_iso
  shortExact f g h := f.hodgeEulerPolynomial_additive g h.exact h.injective h.surjective

/-- Actual Hodge polynomial descent to the rational MHS Grothendieck group. -/
def hodgePolynomialHom : MixedGrothendieckGroup.{u} →+ AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  lift hodgePolynomialInvariant

@[simp] theorem hodgePolynomialHom_objectClass (X : MixedHodgeCat.{u}) :
    hodgePolynomialHom (objectClass X)=X.hodge.hodgeEulerPolynomial := lift_objectClass _ X
end MixedGrothendieckGroup
end CodexAIGC.MixedHodge
