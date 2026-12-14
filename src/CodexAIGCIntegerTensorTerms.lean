import CodexAIGCInfiniteIntegerTorsion
import CodexAIGCIntegerDivisibleTensor
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
open scoped TensorProduct DirectSum
abbrev InfiniteIntegerTerm := ⨁ _ : ℕ, ℤ
abbrev InfiniteRationalTerm := ⨁ _ : ℕ, ℚ
abbrev InfiniteQuotientTerm := ⨁ _ : ℕ, RationalModuloInteger

theorem directSum_two_divisible {I : Type*} [DecidableEq I]
    {V : I → Type*} [∀ i,AddCommGroup (V i)] [∀ i,Module ℤ (V i)]
    (h : ∀ i x, ∃ y : V i, (2 : ℤ) • y = x) :
    ∀ x : ⨁ i,V i, ∃ y : ⨁ i,V i, (2 : ℤ) • y = x := by
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0,smul_zero _⟩
  | add x y hx hy =>
    obtain ⟨x',hx'⟩ := hx
    obtain ⟨y',hy'⟩ := hy
    exact ⟨x'+y',by rw [smul_add,hx',hy']⟩
  | of i x =>
    obtain ⟨y,hy⟩ := h i x
    refine ⟨DirectSum.lof ℤ I V i y,?_⟩
    rw [two_zsmul,← map_add,← two_zsmul,hy]
    rfl

theorem infiniteRational_tensor_zmodTwo_subsingleton :
    Subsingleton (InfiniteRationalTerm ⊗[ℤ] ZMod 2) :=
  tensorZmodTwo_subsingleton (directSum_two_divisible (fun _ => rational_two_divisible))

theorem infiniteQuotient_tensor_zmodTwo_subsingleton :
    Subsingleton (InfiniteQuotientTerm ⊗[ℤ] ZMod 2) :=
  tensorZmodTwo_subsingleton (directSum_two_divisible (fun _ => quotient_two_divisible))

/-- Actual tensor of the integral source term is the infinite two-torsion module. -/
def infiniteInteger_tensor_zmodTwo_equiv :
    InfiniteIntegerTerm ⊗[ℤ] ZMod 2 ≃ₗ[ℤ] InfiniteTwoTorsion :=
  (TensorProduct.directSumLeft ℤ ℤ (fun _ : ℕ => ℤ) (ZMod 2)).trans
    (DirectSum.congrLinearEquiv (fun _ : ℕ => TensorProduct.lid ℤ (ZMod 2)))

theorem infiniteInteger_tensor_zmodTwo_not_finite :
    ¬ Module.Finite ℤ (InfiniteIntegerTerm ⊗[ℤ] ZMod 2) := by
  intro h
  letI := h
  have hf := Module.Finite.equiv infiniteInteger_tensor_zmodTwo_equiv
  exact infiniteTwoTorsion_not_finite hf
end CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
