import CodexAIGCCoefficientPureGrothendieckPolynomialMultiplication
import CodexAIGCCoefficientPureTensorCoherence

/-! The tensor ring structure on the existing full pure-Hodge Grothendieck
group over a real coefficient field. Its laws descend from actual tensor
isomorphisms, not additional relations imposed on the additive quotient. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace CoefficientPureGrothendieckGroup
variable (K : Type u) [Field K] [Algebra K ℝ]

theorem product_comm (x y : CoefficientPureGrothendieckGroup.{u} K) :
    product K x y = product K y x := by
  have h (X : CoefficientHodgeCat.{u} K) :
      tensorBilinear K (objectClass K X) = rightProduct K (objectClass K X) := by
    apply hom_ext K
    intro Y
    change product K (objectClass K X) (objectClass K Y) =
      product K (objectClass K Y) (objectClass K X)
    simp only [product_objects]
    exact objectClass_iso K (CoefficientHodgeCat.tensorBraiding X Y)
  have hx : tensorBilinear K x = rightProduct K x := by
    apply hom_ext K
    intro Y
    exact (DFunLike.congr_fun (h Y) x).symm
  exact DFunLike.congr_fun hx y

theorem product_assoc (x y z : CoefficientPureGrothendieckGroup.{u} K) :
    product K (product K x y) z = product K x (product K y z) := by
  have hXY (X Y : CoefficientHodgeCat.{u} K) :
      tensorBilinear K (product K (objectClass K X) (objectClass K Y)) =
        (tensorBilinear K (objectClass K X)).comp (tensorBilinear K (objectClass K Y)) := by
    apply hom_ext K
    intro Z
    change product K (product K (objectClass K X) (objectClass K Y)) (objectClass K Z) =
      product K (objectClass K X) (product K (objectClass K Y) (objectClass K Z))
    simp only [product_objects]
    exact objectClass_iso K (CoefficientHodgeCat.tensorAssociator X Y Z)
  have hX (X : CoefficientHodgeCat.{u} K) :
      (rightProduct K z).comp (tensorBilinear K (objectClass K X)) =
        (tensorBilinear K (objectClass K X)).comp (rightProduct K z) := by
    apply hom_ext K
    intro Y
    exact DFunLike.congr_fun (hXY X Y) z
  have he : (rightProduct K z).comp (rightProduct K y) =
      rightProduct K (product K y z) := by
    apply hom_ext K
    intro X
    exact DFunLike.congr_fun (hX X) y
  exact DFunLike.congr_fun he x

def unitClass : CoefficientPureGrothendieckGroup.{u} K :=
  objectClass K (CoefficientHodgeCat.tensorUnitObject (R := K))

theorem unit_product (x : CoefficientPureGrothendieckGroup.{u} K) :
    product K (unitClass K) x = x := by
  have he : tensorBilinear K (unitClass K) = AddMonoidHom.id _ := by
    apply hom_ext K
    intro X
    exact objectClass_iso K (CoefficientHodgeCat.tensorLeftUnitor X)
  exact DFunLike.congr_fun he x

theorem product_unit (x : CoefficientPureGrothendieckGroup.{u} K) :
    product K x (unitClass K) = x := by
  rw [product_comm, unit_product]

instance : CommRing (CoefficientPureGrothendieckGroup.{u} K) := {
  (inferInstance : AddCommGroup (CoefficientPureGrothendieckGroup.{u} K)) with
  mul := product K
  one := unitClass K
  mul_assoc := product_assoc K
  one_mul := unit_product K
  mul_one := product_unit K
  mul_comm := product_comm K
  left_distrib x y z := product_add_right K x y z
  right_distrib x y z := product_add_left K x y z
  zero_mul x := DFunLike.congr_fun (tensorBilinear K).map_zero x
  mul_zero x := (tensorBilinear K x).map_zero
}

@[simp] theorem objectClass_mul (X Y : CoefficientHodgeCat.{u} K) :
    objectClass K X * objectClass K Y =
      objectClass K (CoefficientHodgeCat.tensorObject X Y) := product_objects K X Y

@[simp] theorem objectClass_unit :
    objectClass K (CoefficientHodgeCat.tensorUnitObject (R := K)) =
      (1 : CoefficientPureGrothendieckGroup.{u} K) := rfl

def hodgePolynomialRingHom : CoefficientPureGrothendieckGroup.{u} K →+*
    AddMonoidAlgebra ℤ (ℤ × ℤ) := {
  hodgePolynomialHom K with
  map_one' := by
    change hodgePolynomialHom K
      (objectClass K (CoefficientHodgeCat.tensorUnitObject (R := K))) = 1
    rw [hodgePolynomialHom_objectClass]
    exact CoefficientHodgeCat.tensorUnitObject_hodgePolynomial (R := K)
  map_mul' := hodgePolynomialHom_product K
}

@[simp] theorem hodgePolynomialRingHom_objectClass (X : CoefficientHodgeCat.{u} K) :
    hodgePolynomialRingHom K (objectClass K X) = X.hodge.hodgePolynomial :=
  hodgePolynomialHom_objectClass K X

end CoefficientPureGrothendieckGroup
end CodexAIGC.MixedHodge
