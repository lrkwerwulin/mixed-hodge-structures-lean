import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.BilinearBaseChangeTransport
variable {R S V U : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

/-- Scalar extension respects an actually proved comparison of forms. -/
theorem comparison (e : V ≃ₗ[R] U) (Q : LinearMap.BilinForm R V)
    (Q' : LinearMap.BilinForm R U) (hQ : ∀ x y, Q x y = Q' (e x) (e y))
    (x y : S ⊗[R] V) :
    Q.baseChange S x y = Q'.baseChange S
      ((e.baseChange R S _ _) x) ((e.baseChange R S _ _) y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => simp only [LinearEquiv.baseChange_tmul,LinearMap.BilinForm.baseChange_tmul,hQ]
    | add y z hy hz => simp only [map_add,hy,hz]
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]
end CodexAIGC.MixedHodge.BilinearBaseChangeTransport