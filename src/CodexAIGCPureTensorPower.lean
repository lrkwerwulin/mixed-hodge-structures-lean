import CodexAIGCPureTensorHodgeNumbers
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! Actual finite tensor powers, with purity derived recursively from the tensor construction. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open Complexification
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

instance tensorPowerFiniteDimensional (n : ℕ) : FiniteDimensional ℚ (TensorPower ℚ n V) := by
  classical
  exact Module.Finite.of_basis
    (Basis.piTensorProduct (fun _ : Fin n => Module.finBasis ℚ V))

/-- Separate the final factor using the genuine finite tensor-product equivalences. -/
def tensorPowerSuccEquiv (n : ℕ) :
    TensorPower ℚ n V ⊗[ℚ] V ≃ₗ[ℚ] TensorPower ℚ (n+1) V :=
  (TensorProduct.congr (LinearEquiv.refl ℚ (TensorPower ℚ n V))
    (PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => V) 0).symm).trans
    TensorPower.mulEquiv

omit [FiniteDimensional ℚ V] in
@[simp] theorem tensorPowerSuccEquiv_tprod (n : ℕ) (f : Fin n → V) (v : V) :
    tensorPowerSuccEquiv n ((PiTensorProduct.tprod ℚ f) ⊗ₜ[ℚ] v) =
      PiTensorProduct.tprod ℚ (Fin.append f (fun _ : Fin 1 => v)) := by
  have hs : (PiTensorProduct.subsingletonEquiv (R := ℚ)
      (s := fun _ : Fin 1 => V) 0).symm v =
      PiTensorProduct.tprod ℚ (fun _ : Fin 1 => v) := by
    apply (PiTensorProduct.subsingletonEquiv (R := ℚ)
      (s := fun _ : Fin 1 => V) 0).injective
    simp
  change TensorPower.mulEquiv
    ((PiTensorProduct.tprod ℚ f) ⊗ₜ[ℚ]
      (PiTensorProduct.subsingletonEquiv (R := ℚ)
        (s := fun _ : Fin 1 => V) 0).symm v) = _
  rw [hs]
  exact TensorPower.tprod_mul_tprod ℚ f (fun _ : Fin 1 => v)
/-- Actual rational tensor powers commute with extension of scalars to `ℂ`. -/
def tensorPowerComplexificationEquiv : (n : ℕ) →
    Carrier (TensorPower ℚ n V) ≃ₗ[ℂ] TensorPower ℂ n (Carrier V)
  | 0 => ((PiTensorProduct.isEmptyEquiv (R := ℚ)
      (s := fun _ : Fin 0 => V) (Fin 0)).baseChange ℚ ℂ).trans
      ((TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ).trans
        (PiTensorProduct.isEmptyEquiv (R := ℂ)
          (s := fun _ : Fin 0 => Carrier V) (Fin 0)).symm)
  | n+1 => ((tensorPowerSuccEquiv (V := V) n).baseChange ℚ ℂ).symm.trans
      (tensorComplexificationEquiv.trans
        ((TensorProduct.congr (tensorPowerComplexificationEquiv n)
          (LinearEquiv.refl ℂ (Carrier V))).trans
          ((TensorProduct.congr (LinearEquiv.refl ℂ (TensorPower ℂ n (Carrier V)))
            (PiTensorProduct.subsingletonEquiv (R := ℂ)
              (s := fun _ : Fin 1 => Carrier V) 0).symm).trans TensorPower.mulEquiv)))
omit [FiniteDimensional ℚ V] in
/-- The scalar-extension equivalence respects the actual final-factor tensor map. -/
@[simp] theorem tensorPowerComplexificationEquiv_succ_tmul (n : ℕ) (z : ℂ)
    (x : TensorPower ℚ n V) (v : V) :
    tensorPowerComplexificationEquiv (n+1)
      (z ⊗ₜ[ℚ] tensorPowerSuccEquiv n (x ⊗ₜ[ℚ] v)) =
      TensorPower.mulEquiv
        ((tensorPowerComplexificationEquiv n (z ⊗ₜ[ℚ] x)) ⊗ₜ[ℂ]
          (PiTensorProduct.subsingletonEquiv (R := ℂ)
            (s := fun _ : Fin 1 => Carrier V) 0).symm (1 ⊗ₜ[ℚ] v)) := by
  simp [tensorPowerComplexificationEquiv, tensorComplexificationEquiv_tmul]
/-- Dimension of the actual finite rational tensor power. -/
theorem tensorPower_finrank (n : ℕ) :
    Module.finrank ℚ (TensorPower ℚ n V) = (Module.finrank ℚ V)^n := by
  induction n with
  | zero =>
    have he := (PiTensorProduct.isEmptyEquiv (R := ℚ)
      (s := fun _ : Fin 0 => V) (Fin 0)).finrank_eq
    simpa using he
  | succ n ih =>
    have he := (tensorPowerSuccEquiv (V := V) n).finrank_eq.symm
    simpa only [Module.finrank_tensorProduct, ih, pow_succ] using he
namespace PureHodgeStructure
variable {k : ℤ}

/-- Purity of the actual `n`-fold rational tensor power; its weight is `n*k`. -/
def tensorPower (H : PureHodgeStructure V k) :
    (n : ℕ) → PureHodgeStructure (TensorPower ℚ n V) ((n:ℤ)*k)
  | 0 => ((rationalTate 0).dualTransport
      (PiTensorProduct.isEmptyEquiv (R := ℚ) (s := fun _ : Fin 0 => V) (Fin 0)).symm).reweight (by simp)
  | n+1 => (((H.tensorPower n).tensor H).dualTransport (tensorPowerSuccEquiv n)).reweight (by
      push_cast
      ring)

/-- The derived filtration on the actual tensor power uses the genuine tensor convolution. -/
theorem tensorPower_succ_hodge_step (H : PureHodgeStructure V k) (n : ℕ) (p : ℤ) :
    (H.tensorPower (n+1)).hodge.step p =
      (⨆ a : ℤ, (tensorSubspace ((H.tensorPower n).hodge.step a)
        (H.hodge.step (p-a))).map tensorComplexificationEquiv.symm.toLinearMap).map
          ((tensorPowerSuccEquiv n : TensorPower ℚ n V ⊗[ℚ] V ≃ₗ[ℚ]
            TensorPower ℚ (n+1) V).toLinearMap.baseChange ℂ) := by
  rw [tensorPower, reweight_hodge_step]
  change (((H.tensorPower n).tensor H).hodge.step p).map _ = _
  rw [tensor_hodge_step]
end PureHodgeStructure
end CodexAIGC.MixedHodge