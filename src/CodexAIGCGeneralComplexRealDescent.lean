import CodexAIGCRealDescent
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Effective real descent for an arbitrary complex module with an actual
conjugate-semilinear involution. No finite-dimensionality, Hodge structure,
chosen basis, or prior scalar-extension identification is assumed. -/
noncomputable section
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.GeneralComplexRealDescent
variable (U : Type u) [AddCommGroup U] [Module ℂ U]

structure Data where
  involution : U →ₛₗ[starRingEnd ℂ] U
  involutive : Function.Involutive involution

namespace Data
variable {U}

def fixedSubspace (D : Data U) : Submodule ℝ U where
  carrier := {x | D.involution x = x}
  zero_mem' := map_zero D.involution
  add_mem' hx hy := by
    change D.involution _ = _
    change D.involution _ = _ at hx hy
    simp only [map_add,hx,hy]
  smul_mem' r x hx := by
    change D.involution x = x at hx
    change D.involution ((r : ℂ) • x) = (r : ℂ) • x
    rw [D.involution.map_smulₛₗ, hx]
    have hr : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    rw [hr]

@[simp] theorem mem_fixedSubspace (D : Data U) (x : U) :
    x ∈ D.fixedSubspace ↔ D.involution x = x := Iff.rfl

/-- The actual real and imaginary fixed vectors, expressed without a basis. -/
def realPart (D : Data U) (x : U) : D.fixedSubspace :=
  ⟨(1/2 : ℂ) • (x + D.involution x), by
    change D.involution ((1/2 : ℂ) • (x + D.involution x)) = _
    simp only [map_smulₛₗ, map_add, D.involutive x, starRingEnd_apply]
    norm_num
    module⟩

def imaginaryPart (D : Data U) (x : U) : D.fixedSubspace :=
  ⟨(-Complex.I/2 : ℂ) • (x - D.involution x), by
    change D.involution ((-Complex.I/2 : ℂ) • (x - D.involution x)) = _
    simp only [map_smulₛₗ, map_sub, D.involutive x, starRingEnd_apply]
    norm_num
    module⟩

theorem reconstruction (D : Data U) (x : U) :
    (D.realPart x : U) + Complex.I • (D.imaginaryPart x : U) = x := by
  change (1/2 : ℂ) • (x+D.involution x) +
    Complex.I • ((-Complex.I/2 : ℂ) • (x-D.involution x)) = x
  rw [smul_smul]
  have hi : Complex.I * (-Complex.I/2) = (1/2 : ℂ) := by
    rw [← mul_div_assoc, mul_neg, Complex.I_mul_I]
    norm_num
  rw [hi]
  module

theorem realPart_smul_fixed (D : Data U) (z : ℂ) (a : D.fixedSubspace) :
    D.realPart (z • (a : U)) = z.re • a := by
  apply Subtype.ext
  change (1/2 : ℂ) • (z • (a : U)+D.involution (z • (a : U))) = (z.re : ℂ) • (a : U)
  rw [map_smulₛₗ, a.property, ← add_smul, smul_smul]
  congr 1
  apply Complex.ext <;> simp
  all_goals ring

theorem imaginaryPart_smul_fixed (D : Data U) (z : ℂ) (a : D.fixedSubspace) :
    D.imaginaryPart (z • (a : U)) = z.im • a := by
  apply Subtype.ext
  change (-Complex.I/2 : ℂ) • (z • (a : U)-D.involution (z • (a : U))) = (z.im : ℂ) • (a : U)
  rw [map_smulₛₗ, a.property, ← sub_smul, smul_smul]
  congr 1
  apply Complex.ext <;> simp
  all_goals ring

/-- The canonical scalar-extension map, with no chosen comparison. -/
def complexificationMap (D : Data U) : ℂ ⊗[ℝ] D.fixedSubspace →ₗ[ℂ] U :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℂ (D.fixedSubspace →ₗ[ℝ] U) D.fixedSubspace.subtype)

@[simp] theorem complexificationMap_tmul (D : Data U) (z : ℂ) (a : D.fixedSubspace) :
    D.complexificationMap (z ⊗ₜ[ℝ] a) = z • (a : U) := rfl

def inverseCandidate (D : Data U) (x : U) : ℂ ⊗[ℝ] D.fixedSubspace :=
  (1 : ℂ) ⊗ₜ[ℝ] D.realPart x + Complex.I ⊗ₜ[ℝ] D.imaginaryPart x

theorem complexificationMap_inverseCandidate (D : Data U) (x : U) :
    D.complexificationMap (D.inverseCandidate x) = x := by
  simpa only [inverseCandidate, map_add, complexificationMap_tmul, one_smul] using D.reconstruction x

end Data
end CodexAIGC.MixedHodge.GeneralComplexRealDescent