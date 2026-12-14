import CodexAIGCRealHodgeProducts
import CodexAIGCCoefficientHodgeNumbers

/-! Literal real direct-sum Hodge polynomial (book II-2).
Prepared, not yet validated by the pinned Lean compiler. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
namespace RealHodgeCat
universe u

def productComponentEquiv (X Y : RealHodgeCat.{u}) (i : ℤ × ℤ) :
    (productObject X Y).hodge.component i ≃ₗ[ℂ]
      X.hodge.component i × Y.hodge.component i where
  toFun x := (⟨(productComplexEquiv X Y x.val).1,x.property.1⟩,
    ⟨(productComplexEquiv X Y x.val).2,x.property.2⟩)
  invFun x := ⟨(productComplexEquiv X Y).symm (x.1.val,x.2.val), by
    change (productComplexEquiv X Y ((productComplexEquiv X Y).symm (x.1.val,x.2.val))) ∈ (X.hodge.component i).prod (Y.hodge.component i)
    simp only [LinearEquiv.apply_symm_apply,Submodule.mem_prod]
    exact ⟨x.1.property,x.2.property⟩⟩
  left_inv x := by apply Subtype.ext; exact (productComplexEquiv X Y).symm_apply_apply x.val
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

theorem product_hodgeNumber (X Y : RealHodgeCat.{u}) (p q : ℤ) :
    (productObject X Y).hodge.hodgeNumber p q =
      X.hodge.hodgeNumber p q + Y.hodge.hodgeNumber p q := by
  unfold RealHodgeStructure.hodgeNumber
  rw [(productComponentEquiv X Y (p,q)).finrank_eq,Module.finrank_prod]

theorem product_hodgePolynomial (X Y : RealHodgeCat.{u}) :
    (productObject X Y).hodge.hodgePolynomial =
      X.hodge.hodgePolynomial + Y.hodge.hodgePolynomial := by
  ext i
  rcases i with ⟨p,q⟩
  simp only [AddMonoidAlgebra.coe_add,Pi.add_apply,RealHodgeStructure.hodgePolynomial_apply,
    product_hodgeNumber,Nat.cast_add]
end RealHodgeCat
end CodexAIGC.MixedHodge