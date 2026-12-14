import CodexAIGCCanonicalRationalization

/-! The literal module rationalization in Definition 3.1 is canonically
the tensor product with the literal coefficient rationalization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CanonicalRationalization
variable (R : Subring ℝ) (V : Type*) [AddCommGroup V] [Module R V]

def moduleEquiv : (Carrier R ⊗[R] V) ≃ₗ[R] (V ⊗[ℤ] ℚ) :=
  (TensorProduct.comm R (Carrier R) V).trans
    ((TensorProduct.AlgebraTensorModule.assoc ℤ R R V R ℚ).symm.trans
      (TensorProduct.AlgebraTensorModule.congr
        (TensorProduct.rid R V) (LinearEquiv.refl ℤ ℚ)))

@[simp] theorem moduleEquiv_tmul (r : R) (q : ℚ) (v : V) :
    moduleEquiv R V ((r ⊗ₜ[ℤ] q) ⊗ₜ[R] v)=(r • v) ⊗ₜ[ℤ] q := rfl

variable {V} {U : Type*} [AddCommGroup U] [Module R U]

theorem moduleEquiv_naturality (f : V →ₗ[R] U) (x : Carrier R ⊗[R] V) :
    moduleEquiv R U (f.baseChange (Carrier R) x) =
      TensorProduct.map (f.restrictScalars ℤ) (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
        (moduleEquiv R V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a v =>
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul,map_add,ha,hb]
    | tmul r q => simp

end CodexAIGC.MixedHodge.CanonicalRationalization
