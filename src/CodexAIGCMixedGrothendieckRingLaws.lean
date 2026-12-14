import CodexAIGCMixedGrothendieckMultiplication

noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace MixedGrothendieckGroup

def product (x y : MixedGrothendieckGroup.{u}) : MixedGrothendieckGroup.{u} := tensorBilinear x y

@[simp] theorem product_objects (X Y : MixedHodgeCat.{u}) :
    product (objectClass X) (objectClass Y) = objectClass (MixedHodgeCat.tensorObject X Y) := by
  exact tensorBilinear_objects X Y

theorem product_comm (x y : MixedGrothendieckGroup.{u}) : product x y = product y x := by
  let flip (y : MixedGrothendieckGroup.{u}) : MixedGrothendieckGroup.{u} →+ MixedGrothendieckGroup.{u} :=
    { toFun := fun x => product x y
      map_zero' := by simp [product]
      map_add' := by intros; simp [product] }
  have h (X : MixedHodgeCat.{u}) : tensorBilinear (objectClass X) = flip (objectClass X) := by
    apply hom_ext
    intro Y
    exact objectClass_iso (MixedHodgeCat.tensorBraiding X Y)
  have he : tensorBilinear x y = flip x y := by
    have hx : tensorBilinear x = flip x := by
      apply hom_ext
      intro Y
      exact (DFunLike.congr_fun (h Y) x).symm
    exact DFunLike.congr_fun hx y
  exact he

def rightProduct (y : MixedGrothendieckGroup.{u}) : MixedGrothendieckGroup.{u} →+
    MixedGrothendieckGroup.{u} where
  toFun x := product x y
  map_zero' := by simp [product]
  map_add' := by intros; simp [product]

theorem product_assoc (x y z : MixedGrothendieckGroup.{u}) :
    product (product x y) z = product x (product y z) := by
  have hXY (X Y : MixedHodgeCat.{u}) :
      tensorBilinear (product (objectClass X) (objectClass Y)) =
        (tensorBilinear (objectClass X)).comp (tensorBilinear (objectClass Y)) := by
    apply hom_ext
    intro Z
    change product (product (objectClass X) (objectClass Y)) (objectClass Z) = product (objectClass X) (product (objectClass Y) (objectClass Z))
    simp only [product_objects]
    exact objectClass_iso (MixedHodgeCat.tensorAssociator X Y Z)
  have hX (X : MixedHodgeCat.{u}) :
      (rightProduct z).comp (tensorBilinear (objectClass X)) =
        (tensorBilinear (objectClass X)).comp (rightProduct z) := by
    apply hom_ext
    intro Y
    exact DFunLike.congr_fun (hXY X Y) z
  have he : (rightProduct z).comp (rightProduct y) =
      rightProduct (product y z) := by
    apply hom_ext
    intro X
    exact DFunLike.congr_fun (hX X) y
  exact DFunLike.congr_fun he x

def unitClass : MixedGrothendieckGroup.{u} := objectClass MixedHodgeCat.tensorUnitObject

theorem unit_product (x : MixedGrothendieckGroup.{u}) : product unitClass x = x := by
  have he : tensorBilinear unitClass = AddMonoidHom.id _ := by
    apply hom_ext
    intro X
    exact objectClass_iso (MixedHodgeCat.tensorLeftUnitor X)
  exact DFunLike.congr_fun he x

theorem product_unit (x : MixedGrothendieckGroup.{u}) : product x unitClass = x := by
  rw [product_comm, unit_product]

instance : CommRing MixedGrothendieckGroup.{u} := {
  (inferInstance : AddCommGroup MixedGrothendieckGroup.{u}) with
  mul := product
  one := unitClass
  mul_assoc := product_assoc
  one_mul := unit_product
  mul_one := product_unit
  mul_comm := product_comm
  left_distrib x y z := (tensorBilinear x).map_add y z
  right_distrib x y z := by
    exact DFunLike.congr_fun (tensorBilinear.map_add x y) z
  zero_mul x := by
    exact DFunLike.congr_fun tensorBilinear.map_zero x
  mul_zero x := (tensorBilinear x).map_zero
}

@[simp] theorem objectClass_mul (X Y : MixedHodgeCat.{u}) :
    objectClass X * objectClass Y = objectClass (MixedHodgeCat.tensorObject X Y) := product_objects X Y

@[simp] theorem objectClass_unit : objectClass MixedHodgeCat.tensorUnitObject =
    (1 : MixedGrothendieckGroup.{u}) := rfl

theorem hodgePolynomialHom_mul (x y : MixedGrothendieckGroup.{u}) :
    hodgePolynomialHom (x*y) = hodgePolynomialHom x * hodgePolynomialHom y := by
  let left (x : MixedGrothendieckGroup.{u}) := hodgePolynomialHom.comp (tensorBilinear x)
  let right (x : MixedGrothendieckGroup.{u}) : MixedGrothendieckGroup.{u} →+
      AddMonoidAlgebra ℤ (ℤ × ℤ) :=
    { toFun y := hodgePolynomialHom x * hodgePolynomialHom y
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
  have hX (X : MixedHodgeCat.{u}) : left (objectClass X) = right (objectClass X) := by
    apply hom_ext
    intro Y
    simp only [left, right, AddMonoidHom.comp_apply, tensorBilinear_objects,
      hodgePolynomialHom_objectClass, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact X.hodge.tensor_hodgeEulerPolynomial Y.hodge
  let a : MixedGrothendieckGroup.{u} →+ AddMonoidAlgebra ℤ (ℤ × ℤ) :=
    hodgePolynomialHom.comp (rightProduct y)
  let b : MixedGrothendieckGroup.{u} →+ AddMonoidAlgebra ℤ (ℤ × ℤ) :=
    { toFun x := hodgePolynomialHom x * hodgePolynomialHom y
      map_zero' := by simp
      map_add' := by intros; simp [add_mul] }
  have he : a = b := hom_ext _ _ (fun X => DFunLike.congr_fun (hX X) y)
  exact DFunLike.congr_fun he x

/-- The genuine Hodge polynomial is a ring homomorphism on actual rational MHS K0. -/
def hodgePolynomialRingHom : MixedGrothendieckGroup.{u} →+*
    AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  { hodgePolynomialHom with
    map_one' := by
      change hodgePolynomialHom (objectClass MixedHodgeCat.tensorUnitObject) = 1
      rw [hodgePolynomialHom_objectClass]
      exact MixedHodgeCat.tensorUnit_hodgeEulerPolynomial
    map_mul' := hodgePolynomialHom_mul }

@[simp] theorem hodgePolynomialRingHom_objectClass (X : MixedHodgeCat.{u}) :
    hodgePolynomialRingHom (objectClass X) = X.hodge.hodgeEulerPolynomial :=
  hodgePolynomialHom_objectClass X

end MixedGrothendieckGroup
end CodexAIGC.MixedHodge





