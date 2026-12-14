import CodexAIGCCoefficientPureGrothendieckTensorMultiplication
import CodexAIGCCoefficientPureHodgeAdditivity
import CodexAIGCRealHomHodgeNumbers

/-! Multiplicativity of the actual pure-Hodge Laurent polynomial with
respect to tensor multiplication derived on the existing additive K0. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge

namespace CoefficientHodgeStructure
variable {R V U : Type*} [CommRing R] [Algebra R ℝ]
  [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

theorem tensor_hodgePolynomial (H : CoefficientHodgeStructure R V)
    (G : CoefficientHodgeStructure R U) :
    (H.tensor G).hodgePolynomial = H.hodgePolynomial * G.hodgePolynomial := by
  change ((H.realHodge.tensor G.realHodge).transport
    CoefficientTensor.realEquiv.symm).hodgePolynomial =
    H.realHodge.hodgePolynomial * G.realHodge.hodgePolynomial
  rw [RealHodgeStructure.transport_hodgePolynomial, RealHodgeStructure.tensor_hodgePolynomial]

end CoefficientHodgeStructure

namespace CoefficientPureGrothendieckGroup
variable (K : Type*) [Field K] [Algebra K ℝ]

def rightProduct (y : CoefficientPureGrothendieckGroup.{u} K) :
    CoefficientPureGrothendieckGroup.{u} K →+ CoefficientPureGrothendieckGroup.{u} K where
  toFun x := product K x y
  map_zero' := DFunLike.congr_fun (tensorBilinear K).map_zero y
  map_add' x z := product_add_left K x z y

theorem hodgePolynomialHom_product (x y : CoefficientPureGrothendieckGroup.{u} K) :
    hodgePolynomialHom K (product K x y) = hodgePolynomialHom K x * hodgePolynomialHom K y := by
  let left (x : CoefficientPureGrothendieckGroup.{u} K) :=
    (hodgePolynomialHom K).comp (tensorBilinear K x)
  let right (x : CoefficientPureGrothendieckGroup.{u} K) :
      CoefficientPureGrothendieckGroup.{u} K →+ AddMonoidAlgebra ℤ (ℤ × ℤ) := {
    toFun y := hodgePolynomialHom K x * hodgePolynomialHom K y
    map_zero' := by simp
    map_add' := by intros; simp [mul_add] }
  have hX (X : CoefficientHodgeCat.{u} K) : left (objectClass K X) = right (objectClass K X) := by
    apply hom_ext K
    intro Y
    simp only [left, right, AddMonoidHom.comp_apply, tensorBilinear_objects,
      hodgePolynomialHom_objectClass, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact X.hodge.tensor_hodgePolynomial Y.hodge
  let a : CoefficientPureGrothendieckGroup.{u} K →+ AddMonoidAlgebra ℤ (ℤ × ℤ) :=
    (hodgePolynomialHom K).comp (rightProduct K y)
  let b : CoefficientPureGrothendieckGroup.{u} K →+ AddMonoidAlgebra ℤ (ℤ × ℤ) := {
    toFun x := hodgePolynomialHom K x * hodgePolynomialHom K y
    map_zero' := by simp
    map_add' := by intros; simp [add_mul] }
  have he : a = b := hom_ext K _ _ (fun X => DFunLike.congr_fun (hX X) y)
  exact DFunLike.congr_fun he x

end CoefficientPureGrothendieckGroup
end CodexAIGC.MixedHodge
