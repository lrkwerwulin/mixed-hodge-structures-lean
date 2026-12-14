import CodexAIGCFieldPureTensorFiltration
import CodexAIGCFieldMixedDualHelpers
import CodexAIGCCoefficientTensorForm
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! Genuine tensor powers over a real coefficient field, including the actual
field R of the real multilinear constructions in Definition 2.3. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
namespace FieldTensorPowers
open FieldComplexification
variable {K V : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

instance finiteDimensional (n : ℕ) : FiniteDimensional K (TensorPower K n V) := by
  classical
  exact Module.Finite.of_basis
    (Basis.piTensorProduct (fun _ : Fin n => Module.finBasis K V))

def succEquiv (n : ℕ) : TensorPower K n V ⊗[K] V ≃ₗ[K] TensorPower K (n+1) V :=
  (TensorProduct.congr (LinearEquiv.refl K (TensorPower K n V))
    (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => V) 0).symm).trans
      TensorPower.mulEquiv

omit [FiniteDimensional K V] in
@[simp] theorem succEquiv_tprod (n : ℕ) (f : Fin n → V) (v : V) :
    succEquiv n ((PiTensorProduct.tprod K f) ⊗ₜ[K] v) =
      PiTensorProduct.tprod K (Fin.append f (fun _ : Fin 1 => v)) := by
  have hs : (PiTensorProduct.subsingletonEquiv (R := K)
      (s := fun _ : Fin 1 => V) 0).symm v = PiTensorProduct.tprod K (fun _ : Fin 1 => v) := by
    apply (PiTensorProduct.subsingletonEquiv (R := K)
      (s := fun _ : Fin 1 => V) 0).injective
    simp
  change TensorPower.mulEquiv ((PiTensorProduct.tprod K f) ⊗ₜ[K]
    (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => V) 0).symm v) = _
  rw [hs]
  exact TensorPower.tprod_mul_tprod K f (fun _ : Fin 1 => v)

variable [Algebra K ℂ]

/-- The actual tensor powers commute with native complexification. -/
def complexEquiv : (n : ℕ) →
    Carrier (K := K) (TensorPower K n V) ≃ₗ[ℂ] TensorPower ℂ n (Carrier (K := K) V)
  | 0 => ((PiTensorProduct.isEmptyEquiv (R := K)
      (s := fun _ : Fin 0 => V) (Fin 0)).baseChange K ℂ).trans
      ((TensorProduct.AlgebraTensorModule.rid K ℂ ℂ).trans
        (PiTensorProduct.isEmptyEquiv (R := ℂ)
          (s := fun _ : Fin 0 => Carrier (K := K) V) (Fin 0)).symm)
  | n+1 => ((succEquiv (V := V) n).baseChange K ℂ).symm.trans
      (CoefficientTensor.complexEquiv.trans
        ((TensorProduct.congr (complexEquiv n)
          (LinearEquiv.refl ℂ (Carrier (K := K) V))).trans
          ((TensorProduct.congr (LinearEquiv.refl ℂ (TensorPower ℂ n (Carrier (K := K) V)))
            (PiTensorProduct.subsingletonEquiv (R := ℂ)
              (s := fun _ : Fin 1 => Carrier (K := K) V) 0).symm).trans TensorPower.mulEquiv)))

omit [FiniteDimensional K V] in
@[simp] theorem complexEquiv_succ_tmul (n : ℕ) (z : ℂ) (x : TensorPower K n V) (v : V) :
    complexEquiv (n+1) (z ⊗ₜ[K] succEquiv n (x ⊗ₜ[K] v)) =
      TensorPower.mulEquiv ((complexEquiv n (z ⊗ₜ[K] x)) ⊗ₜ[ℂ]
        (PiTensorProduct.subsingletonEquiv (R := ℂ)
          (s := fun _ : Fin 1 => Carrier (K := K) V) 0).symm (1 ⊗ₜ[K] v)) := by
  simp [complexEquiv, CoefficientTensor.complexEquiv_tmul]

omit [Algebra K ℂ] in
theorem finrank (n : ℕ) : Module.finrank K (TensorPower K n V) = (Module.finrank K V)^n := by
  induction n with
  | zero =>
    have he := (PiTensorProduct.isEmptyEquiv (R := K)
      (s := fun _ : Fin 0 => V) (Fin 0)).finrank_eq
    simpa using he
  | succ n ih =>
    have he := (succEquiv (K := K) (V := V) n).finrank_eq.symm
    simpa only [Module.finrank_tensorProduct, ih, pow_succ] using he

end FieldTensorPowers

namespace FieldPureHodgeStructure
open FieldComplexification FieldTensorPowers
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] {k : ℤ}

/-- The actual coefficient scalar line in type (0,0). -/
def scalarUnit : FieldPureHodgeStructure K K 0 where
  hodge := DecreasingFiltration.concentrated 0
  opposed := by
    intro p
    by_cases hp : p ≤ 0
    · have hq : ¬0-p+1 ≤ 0 := by omega
      simpa only [DecreasingFiltration.concentrated, hp, hq, if_true, if_false,
        conjSubmodule_bot] using (isCompl_top_bot : IsCompl
          (⊤ : Submodule ℂ (Carrier (K := K) K)) ⊥)
    · have hq : 0-p+1 ≤ 0 := by omega
      simpa only [DecreasingFiltration.concentrated, hp, hq, if_true, if_false,
        conjSubmodule_top] using (isCompl_bot_top : IsCompl
          (⊥ : Submodule ℂ (Carrier (K := K) K)) ⊤)

def forwardTransport (H : FieldPureHodgeStructure K V k) (e : V ≃ₗ[K] U) :
    FieldPureHodgeStructure K U k := H.transport e.symm

@[simp] theorem forwardTransport_hodge_step (H : FieldPureHodgeStructure K V k)
    (e : V ≃ₗ[K] U) (p : ℤ) :
    (H.forwardTransport e).hodge.step p = (H.hodge.step p).map (e.toLinearMap.baseChange ℂ) := by
  rw [forwardTransport, transport_hodge_step]
  rw [show e.symm.toLinearMap.baseChange ℂ = (e.baseChange K ℂ).symm.toLinearMap from rfl]
  rw [Submodule.comap_equiv_eq_map_symm]
  rfl

/-- The actual n-fold tensor power, with purity derived from the true tensor construction. -/
def tensorPower (H : FieldPureHodgeStructure K V k) :
    (n : ℕ) → FieldPureHodgeStructure K (TensorPower K n V) ((n:ℤ)*k)
  | 0 => ((scalarUnit (K := K)).transport
      (PiTensorProduct.isEmptyEquiv (R := K) (s := fun _ : Fin 0 => V) (Fin 0))).reweight (by simp)
  | n+1 => (((H.tensorPower n).tensor H).forwardTransport (succEquiv n)).reweight (by
      push_cast
      ring)

theorem tensorPower_succ_hodge_step (H : FieldPureHodgeStructure K V k) (n : ℕ) (p : ℤ) :
    (H.tensorPower (n+1)).hodge.step p =
      (⨆ a : ℤ, (tensorSubspace ((H.tensorPower n).hodge.step a)
        (H.hodge.step (p-a))).map FieldTensor.tensorComplexificationEquiv.symm.toLinearMap).map
          ((succEquiv (K := K) (V := V) n).toLinearMap.baseChange ℂ) := by
  rw [tensorPower, reweight_hodge_step, forwardTransport_hodge_step, tensor_hodge_step]

end FieldPureHodgeStructure
end CodexAIGC.MixedHodge
