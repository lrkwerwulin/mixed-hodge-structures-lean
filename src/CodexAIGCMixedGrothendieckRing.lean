import CodexAIGCMixedGrothendieckGroup
import Mathlib.RingTheory.FreeCommRing
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-! Tensor presentation of the rational mixed Hodge Grothendieck ring.
The additive comparison with the free-abelian presentation is a separate target. -/
noncomputable section
universe u v
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification

namespace MixedHodgeCat
/-- The actual universe-compatible tensor unit has Hodge polynomial one. -/
theorem tensorUnit_hodgeEulerPolynomial : tensorUnitObject.{u}.hodge.hodgeEulerPolynomial = 1 := by
  let H := tensorUnitObject.{u}.hodge
  have hF : H.hodge.step 0=⊤ := by
    change ((rationalTateMixed 0).hodge.step 0).comap
      ((ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap.baseChange ℂ) = ⊤
    simp
  have hW : H.weight.complexify.step 0=⊤ := by
    change (((rationalTateMixed 0).weight.step 0).comap
      (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap).baseChange ℂ = ⊤
    simp
  have hI : H.deligneComponent 0 0=⊤ := by
    rw [MixedHodgeStructure.deligneComponent,MixedHodgeStructure.deligneEnvelope]
    simp only [zero_add]
    rw [hF,hW]
    simp
  have hd : Module.finrank ℂ (Carrier (ULift.{u} ℚ))=1 := by
    rw [Module.finrank_baseChange (R:=ℂ) (S:=ℚ)]
    exact (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).finrank_eq.trans (CommSemiring.finrank_self ℚ)
  have hn : H.hodgeNumber 0 0=1 := by
    rw [H.hodgeNumber_eq_deligne_finrank]
    exact (LinearEquiv.ofEq _ _ hI).finrank_eq.trans ((finrank_top ℂ _).trans hd)
  have hnonzero : H.hodgeEulerPolynomial ≠ 0 := by
    intro hz
    have hc := congrArg (fun a : AddMonoidAlgebra ℤ (ℤ × ℤ) => a (0,0)) hz
    rw [H.hodgeEulerPolynomial_apply, hn] at hc
    change (1 : ℤ)=0 at hc
    norm_num at hc
  have he := hodgeEulerPolynomial_iso (tensorLeftUnitor tensorUnitObject.{u})
  change (H.tensor H).hodgeEulerPolynomial=H.hodgeEulerPolynomial at he
  rw [H.tensor_hodgeEulerPolynomial H] at he
  have hp : H.hodgeEulerPolynomial*(H.hodgeEulerPolynomial-1)=0 := by
    rw [mul_sub,mul_one,he,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hnonzero)
end MixedHodgeCat


namespace MixedTensorPresentationRing
abbrev Free := FreeCommRing MixedHodgeCat.{u}

/-- Actual iso/short-exact relations, together with actual tensor multiplication and unit. -/
inductive Relation : Free.{u} → Prop
  | iso {X Y : MixedHodgeCat.{u}} (e : X ≅ Y) : Relation (FreeCommRing.of X-FreeCommRing.of Y)
  | shortExact {X Y Z : MixedHodgeCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
      (h : MixedHodgeCat.ShortExactData f g) :
      Relation (FreeCommRing.of Y-FreeCommRing.of X-FreeCommRing.of Z)
  | tensor (X Y : MixedHodgeCat.{u}) :
      Relation (FreeCommRing.of (MixedHodgeCat.tensorObject X Y)-FreeCommRing.of X*FreeCommRing.of Y)
  | unit : Relation (FreeCommRing.of MixedHodgeCat.tensorUnitObject.{u}-1)

def relations : Ideal Free.{u} := Ideal.span {x | Relation x}
end MixedTensorPresentationRing

/-- The tensor ring presentation; its additive identification with K0 is kept explicit. -/
abbrev MixedTensorPresentationRing := MixedTensorPresentationRing.Free.{u} ⧸ MixedTensorPresentationRing.relations

namespace MixedTensorPresentationRing

def objectClass (X : MixedHodgeCat.{u}) : MixedTensorPresentationRing.{u} :=
  Ideal.Quotient.mk relations (FreeCommRing.of X)

private theorem relation_zero {r : Free.{u}} (hr : Relation r) : Ideal.Quotient.mk relations r=0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hr)

theorem objectClass_iso {X Y : MixedHodgeCat.{u}} (e : X ≅ Y) : objectClass X=objectClass Y := by
  apply sub_eq_zero.mp
  exact (map_sub (Ideal.Quotient.mk relations) _ _).symm.trans (relation_zero (.iso e))

theorem objectClass_shortExact {X Y Z : MixedHodgeCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : MixedHodgeCat.ShortExactData f g) : objectClass Y=objectClass X+objectClass Z := by
  have he := relation_zero (.shortExact f g h)
  simp only [map_sub] at he
  change objectClass Y-objectClass X-objectClass Z=0 at he
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact he)

@[simp] theorem objectClass_tensor (X Y : MixedHodgeCat.{u}) :
    objectClass (MixedHodgeCat.tensorObject X Y)=objectClass X*objectClass Y := by
  apply sub_eq_zero.mp
  exact (by simpa only [map_sub,map_mul,objectClass] using relation_zero (.tensor X Y))

@[simp] theorem objectClass_unit : objectClass MixedHodgeCat.tensorUnitObject.{u}=1 := by
  apply sub_eq_zero.mp
  exact (by simpa only [map_sub,map_one,objectClass] using relation_zero Relation.unit)

/-- Universal data of an additive multiplicative invariant; no numerical fields are attached to MHS. -/
structure MultiplicativeInvariant (R : Type v) [CommRing R]
    extends MixedGrothendieckGroup.AdditiveInvariant.{u} R where
  tensor : ∀ X Y,value (MixedHodgeCat.tensorObject X Y)=value X*value Y
  unit : value MixedHodgeCat.tensorUnitObject=1

variable {R : Type v} [CommRing R]

private theorem relations_le_ker (a : MultiplicativeInvariant.{u} R) :
    relations ≤ RingHom.ker (FreeCommRing.lift a.value) := by
  apply Ideal.span_le.mpr
  intro r hr
  change FreeCommRing.lift a.value r=0
  cases hr with
  | iso e => simp only [map_sub,FreeCommRing.lift_of,a.iso e,sub_self]
  | shortExact f g h =>
    simp only [map_sub,FreeCommRing.lift_of,a.shortExact f g h,add_sub_cancel_left,sub_self]
  | tensor X Y => simp only [map_sub,map_mul,FreeCommRing.lift_of,a.tensor,sub_self]
  | unit => simp only [map_sub,map_one,FreeCommRing.lift_of,a.unit,sub_self]

def lift (a : MultiplicativeInvariant.{u} R) : MixedTensorPresentationRing.{u} →+* R :=
  Ideal.Quotient.lift relations (FreeCommRing.lift a.value) (fun _ hr => relations_le_ker a hr)

@[simp] theorem lift_objectClass (a : MultiplicativeInvariant.{u} R) (X : MixedHodgeCat.{u}) :
    lift a (objectClass X)=a.value X := by
  exact (Ideal.Quotient.lift_mk _ _ _).trans (FreeCommRing.lift_of _ _)

theorem lift_unique (a : MultiplicativeInvariant.{u} R) (f : MixedTensorPresentationRing.{u} →+* R)
    (hf : ∀ X,f (objectClass X)=a.value X) : f=lift a := by
  have he : f.comp (Ideal.Quotient.mk relations)=(lift a).comp (Ideal.Quotient.mk relations) := by
    apply FreeCommRing.hom_ext
    intro X
    exact (hf X).trans (lift_objectClass a X).symm
  apply RingHom.ext
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun he y

/-- The actual Hodge polynomial satisfies every relation of the tensor presentation. -/
def hodgePolynomialInvariant : MultiplicativeInvariant.{u} (AddMonoidAlgebra ℤ (ℤ × ℤ)) where
  __ := MixedGrothendieckGroup.hodgePolynomialInvariant
  tensor X Y := X.hodge.tensor_hodgeEulerPolynomial Y.hodge
  unit := MixedHodgeCat.tensorUnit_hodgeEulerPolynomial

def hodgePolynomialHom : MixedTensorPresentationRing.{u} →+* AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  lift hodgePolynomialInvariant

@[simp] theorem hodgePolynomialHom_objectClass (X : MixedHodgeCat.{u}) :
    hodgePolynomialHom (objectClass X)=X.hodge.hodgeEulerPolynomial := lift_objectClass _ X

/-- The canonical additive comparison from the actual free-abelian K0 presentation. -/
def canonicalGroupMap : MixedGrothendieckGroup.{u} →+ MixedTensorPresentationRing.{u} :=
  MixedGrothendieckGroup.lift {
    value := objectClass
    iso := objectClass_iso
    shortExact := objectClass_shortExact }

@[simp] theorem canonicalGroupMap_objectClass (X : MixedHodgeCat.{u}) :
    canonicalGroupMap (MixedGrothendieckGroup.objectClass X)=objectClass X :=
  MixedGrothendieckGroup.lift_objectClass _ X

/-- Hodge polynomial descent commutes with the actual additive comparison. -/
theorem hodgePolynomial_comparison : hodgePolynomialHom.toAddMonoidHom.comp canonicalGroupMap =
    MixedGrothendieckGroup.hodgePolynomialHom := by
  apply MixedGrothendieckGroup.lift_unique
  intro X
  simp [MixedGrothendieckGroup.hodgePolynomialInvariant]
end MixedTensorPresentationRing

end CodexAIGC.MixedHodge
