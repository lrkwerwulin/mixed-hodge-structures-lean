import CodexAIGCCoefficientPureGrothendieckRing

/-! Source 2.8 over an arbitrary original coefficient ring.
The ring claim includes descent of the ACTUAL ordinary tensor to the
existing additive Grothendieck group. It is kept as a proposition;
the established active ring implementation has field coefficients.
-/

noncomputable section
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
variable (R : Subring ℝ) [IsNoetherianRing R]

structure TensorGrothendieckRingData where
  product : CoefficientPureGrothendieckGroup R →+
    CoefficientPureGrothendieckGroup R →+ CoefficientPureGrothendieckGroup R
  unit : CoefficientPureGrothendieckGroup R
  objects : ∀ X Y : CoefficientHodgeCat R,
    product (CoefficientPureGrothendieckGroup.objectClass R X)
        (CoefficientPureGrothendieckGroup.objectClass R Y) =
      CoefficientPureGrothendieckGroup.objectClass R (CoefficientHodgeCat.tensorObject X Y)
  unit_object : unit = CoefficientPureGrothendieckGroup.objectClass R
    (CoefficientHodgeCat.tensorUnitObject (R := R))
  assoc : ∀ x y z, product (product x y) z = product x (product y z)
  comm : ∀ x y, product x y = product y x
  unit_left : ∀ x, product unit x = x
  unit_right : ∀ x, product x unit = x
  polynomial_product : ∀ x y,
    CoefficientPureGrothendieckGroup.hodgePolynomialHom R (product x y) =
      CoefficientPureGrothendieckGroup.hodgePolynomialHom R x *
        CoefficientPureGrothendieckGroup.hodgePolynomialHom R y
  polynomial_unit : CoefficientPureGrothendieckGroup.hodgePolynomialHom R unit = 1

/-- The general-R claim in 2.8, with its usually hidden tensor-descent
condition spelled out on the EXISTING additive quotient. -/
def printed_2_8_statement : Prop := Nonempty (TensorGrothendieckRingData R)

theorem lemma_2_8_field (hR : IsField R) : Nonempty (TensorGrothendieckRingData R) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
