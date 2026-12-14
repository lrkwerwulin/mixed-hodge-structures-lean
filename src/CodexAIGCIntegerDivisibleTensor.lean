import CodexAIGCIntegerQuotientSequence
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic
noncomputable section
namespace CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
open scoped TensorProduct

/-- Multiplication by two is genuinely surjective on Q as an integer module. -/
theorem rational_two_divisible (q : ℚ) : ∃ r : ℚ, (2 : ℤ) • r = q := by
  refine ⟨q/2,?_⟩
  change (2 : ℚ) * (q/2) = q
  ring

/-- The actual quotient Q/Z retains this divisibility. -/
theorem quotient_two_divisible (q : RationalModuloInteger) :
    ∃ r : RationalModuloInteger, (2 : ℤ) • r = q := by
  obtain ⟨x,rfl⟩ := integerLattice.mkQ_surjective q
  obtain ⟨y,hy⟩ := rational_two_divisible x
  refine ⟨integerLattice.mkQ y,?_⟩
  rw [← map_smul,hy]

theorem zmodTwo_zsmul (z : ZMod 2) : (2 : ℤ) • z = 0 := by
  rw [zsmul_eq_mul]
  change (2 : ZMod 2) * z = 0
  have hc : (2 : ZMod 2) = 0 := by decide
  rw [hc,zero_mul]

/-- Tensoring a genuinely two-divisible integer module with Z/2 gives zero. -/
theorem tensorZmodTwo_subsingleton {V : Type*} [AddCommGroup V] [Module ℤ V]
    (h : ∀ x : V, ∃ y : V, (2 : ℤ) • y = x) :
    Subsingleton (V ⊗[ℤ] ZMod 2) := by
  have hz (x : V ⊗[ℤ] ZMod 2) : x=0 := by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | add x y hx hy => simp only [hx,hy,add_zero]
    | tmul x z =>
      obtain ⟨y,rfl⟩ := h x
      rw [two_zsmul,TensorProduct.add_tmul,← TensorProduct.tmul_add,← two_zsmul z,
        zmodTwo_zsmul,TensorProduct.tmul_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem rational_tensor_zmodTwo_subsingleton : Subsingleton (ℚ ⊗[ℤ] ZMod 2) :=
  tensorZmodTwo_subsingleton rational_two_divisible

theorem quotient_tensor_zmodTwo_subsingleton :
    Subsingleton (RationalModuloInteger ⊗[ℤ] ZMod 2) :=
  tensorZmodTwo_subsingleton quotient_two_divisible
end CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
