import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Module.Rat

noncomputable section
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
namespace CodexAIGC.RationalTensorTorsion

theorem one_tmul_eq_zero_iff {M : Type*} [AddCommGroup M] [Module ℤ M] (x : M) :
    (1 : ℚ) ⊗ₜ[ℤ] x = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  have h := IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ M 1) (m := x)
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := h.mp hx
    refine ⟨n.val, mem_nonZeroDivisors_iff_ne_zero.mp n.property, ?_⟩
    have hn' : (inferInstance : Module ℤ M).smul n.val x = 0 := hn
    exact (int_smul_eq_zsmul (inferInstance : Module ℤ M) n.val x).symm.trans hn'
  · rintro ⟨n, hn, hx⟩
    apply h.mpr
    refine ⟨⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩, ?_⟩
    change (inferInstance : Module ℤ M).smul n x = 0
    exact (int_smul_eq_zsmul (inferInstance : Module ℤ M) n x).trans hx

end CodexAIGC.RationalTensorTorsion
