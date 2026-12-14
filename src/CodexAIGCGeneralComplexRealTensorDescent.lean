import CodexAIGCGeneralComplexRealDescentNaturality
import CodexAIGCRealHodgeTensor

/-! Tensor descent for arbitrary conjugate-semilinear involutions.
The fixed-tensor comparison is derived from canonical complexification
maps and genuine tensor scalar extension, without a splitting hypothesis. -/
noncomputable section
open scoped TensorProduct
universe u v
namespace CodexAIGC.MixedHodge.GeneralComplexRealDescent
open RealComplexification
variable {U : Type u} {V : Type v} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
namespace Data

def tensor (D : Data U) (E : Data V) : Data (U ⊗[ℂ] V) where
  involution := TensorProduct.map D.involution E.involution
  involutive x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => simp only [TensorProduct.map_tmul,D.involutive x,E.involutive y]

@[simp] theorem tensor_involution_tmul (D : Data U) (E : Data V) (x : U) (y : V) :
    (D.tensor E).involution (x ⊗ₜ[ℂ] y) = D.involution x ⊗ₜ[ℂ] E.involution y := rfl

/-- The actual scalar extension of the tensor product of the two fixed
real modules, followed by the two effective-descent comparisons. -/
def tensorComplexificationEquiv (D : Data U) (E : Data V) :
    Carrier (D.fixedSubspace ⊗[ℝ] E.fixedSubspace) ≃ₗ[ℂ] U ⊗[ℂ] V :=
  RealComplexification.tensorComplexificationEquiv.trans
    (TensorProduct.congr D.complexificationEquiv E.complexificationEquiv)

@[simp] theorem tensorComplexificationEquiv_tmul (D : Data U) (E : Data V)
    (z : ℂ) (a : D.fixedSubspace) (b : E.fixedSubspace) :
    D.tensorComplexificationEquiv E (z ⊗ₜ[ℝ] (a ⊗ₜ[ℝ] b)) =
      (z • (a : U)) ⊗ₜ[ℂ] (b : V) := by
  simp [tensorComplexificationEquiv, LinearEquiv.trans_apply]

theorem tensorComplexificationEquiv_conjugation (D : Data U) (E : Data V)
    (x : Carrier (D.fixedSubspace ⊗[ℝ] E.fixedSubspace)) :
    D.tensorComplexificationEquiv E (conj x) =
      (D.tensor E).involution (D.tensorComplexificationEquiv E x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add,map_add,ha,hb]
    | tmul a b =>
      rw [conj_tmul, tensorComplexificationEquiv_tmul,
        tensorComplexificationEquiv_tmul, tensor_involution_tmul,
        D.involution.map_smulₛₗ, a.property, b.property]
      rfl

/-- Canonical original-real tensor product is precisely the real fixed
subspace of the actual complex tensor involution. -/
def tensorFixedEquiv (D : Data U) (E : Data V) :
    D.fixedSubspace ⊗[ℝ] E.fixedSubspace ≃ₗ[ℝ] (D.tensor E).fixedSubspace :=
  (D.tensor E).fixedOfComplexificationEquiv _ (D.tensorComplexificationEquiv E)
    (D.tensorComplexificationEquiv_conjugation E)

@[simp] theorem tensorFixedEquiv_tmul (D : Data U) (E : Data V)
    (a : D.fixedSubspace) (b : E.fixedSubspace) :
    (D.tensorFixedEquiv E (a ⊗ₜ[ℝ] b) : U ⊗[ℂ] V) = (a : U) ⊗ₜ[ℂ] (b : V) := by
  change D.tensorComplexificationEquiv E ((1 : ℂ) ⊗ₜ[ℝ] (a ⊗ₜ[ℝ] b)) = _
  rw [tensorComplexificationEquiv_tmul,one_smul]

end Data
end CodexAIGC.MixedHodge.GeneralComplexRealDescent