import CodexAIGCVoisinCh02ComplexifiedTypes
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.Tactic.LinearCombination

/-! The type-(1,1) criterion needed by Chapter 3. This is a statement
about the actual scalar extension ℂ ⊗[ℝ] V, not a formal bidegree label.
It proves both implications and does not assume a bigrading theorem. -/
noncomputable section
open scoped TensorProduct

namespace CodexAIGC.Voisin.Ch02

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def BilinearIsTypeOneOne (J : V →ₗ[ℝ] V) (B : LinearMap.BilinForm ℝ V) : Prop :=
  (∀ x ∈ tangentTypeOneZero J, ∀ y ∈ tangentTypeOneZero J,
    B.baseChange ℂ x y = 0) ∧
  (∀ x ∈ tangentTypeZeroOne J, ∀ y ∈ tangentTypeZeroOne J,
    B.baseChange ℂ x y = 0)

theorem bilinear_baseChange_invariant (J : V →ₗ[ℝ] V) (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ u v, B (J u) (J v) = B u v) (x y : RealComplexification V) :
    B.baseChange ℂ (complexifiedEndomorphism J x) (complexifiedEndomorphism J y) =
      B.baseChange ℂ x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul d v => simp [complexifiedEndomorphism, hB]
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]

theorem bilinear_typeOneOne_of_invariant (J : V →ₗ[ℝ] V) (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ u v, B (J u) (J v) = B u v) : BilinearIsTypeOneOne J B := by
  constructor
  · intro x hx y hy
    have h := bilinear_baseChange_invariant J B hB x y
    rw [(mem_tangentTypeOneZero J x).mp hx, (mem_tangentTypeOneZero J y).mp hy] at h
    simp only [map_smul, LinearMap.smul_apply, smul_smul, Complex.I_mul_I,
      neg_one_smul] at h
    linear_combination -h / 2
  · intro x hx y hy
    have h := bilinear_baseChange_invariant J B hB x y
    rw [(mem_tangentTypeZeroOne J x).mp hx, (mem_tangentTypeZeroOne J y).mp hy] at h
    simp only [map_smul, LinearMap.smul_apply, smul_smul, neg_mul_neg,
      Complex.I_mul_I, neg_one_smul] at h
    linear_combination -h / 2

theorem bilinear_invariant_of_typeOneOne (J : V →ₗ[ℝ] V)
    (hJ : J.comp J = -LinearMap.id) (B : LinearMap.BilinForm ℝ V)
    (hB : BilinearIsTypeOneOne J B) : ∀ u v, B (J u) (J v) = B u v := by
  have hc (x y : RealComplexification V) :
      B.baseChange ℂ (complexifiedEndomorphism J x) (complexifiedEndomorphism J y) =
        B.baseChange ℂ x y := by
    rcases complexified_tangent_type_decomposition J hJ x with ⟨x₁,hx₁,x₂,hx₂,hx⟩
    rcases complexified_tangent_type_decomposition J hJ y with ⟨y₁,hy₁,y₂,hy₂,hy⟩
    have hxx₁ := (mem_tangentTypeOneZero J x₁).mp hx₁
    have hxx₂ := (mem_tangentTypeZeroOne J x₂).mp hx₂
    have hyy₁ := (mem_tangentTypeOneZero J y₁).mp hy₁
    have hyy₂ := (mem_tangentTypeZeroOne J y₂).mp hy₂
    rw [hx, hy]
    simp only [map_add, LinearMap.add_apply, hxx₁, hxx₂, hyy₁, hyy₂,
      map_smul, LinearMap.smul_apply, smul_smul,
      hB.1 x₁ hx₁ y₁ hy₁, hB.2 x₂ hx₂ y₂ hy₂, smul_zero]
    simp [← mul_assoc]
  intro u v
  have h := hc ((1 : ℂ) ⊗ₜ[ℝ] u) ((1 : ℂ) ⊗ₜ[ℝ] v)
  simpa [complexifiedEndomorphism] using congrArg Complex.re h

theorem bilinear_typeOneOne_iff_invariant (J : V →ₗ[ℝ] V)
    (hJ : J.comp J = -LinearMap.id) (B : LinearMap.BilinForm ℝ V) :
    BilinearIsTypeOneOne J B ↔ ∀ u v, B (J u) (J v) = B u v :=
  ⟨bilinear_invariant_of_typeOneOne J hJ B, bilinear_typeOneOne_of_invariant J B⟩

end CodexAIGC.Voisin.Ch02
