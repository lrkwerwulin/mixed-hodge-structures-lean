import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.Module

noncomputable section
open scoped TensorProduct

namespace CodexAIGC.Voisin.Ch02

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev RealComplexification (V : Type*) [AddCommGroup V] [Module ℝ V] := ℂ ⊗[ℝ] V

def complexifiedEndomorphism (J : V →ₗ[ℝ] V) :
    RealComplexification V →ₗ[ℂ] RealComplexification V := J.baseChange ℂ

theorem complexifiedEndomorphism_square (J : V →ₗ[ℝ] V)
    (hJ : J.comp J = -LinearMap.id) (v : RealComplexification V) :
    complexifiedEndomorphism J (complexifiedEndomorphism J v) = -v := by
  have h : (complexifiedEndomorphism J).comp (complexifiedEndomorphism J) = -LinearMap.id := by
    unfold complexifiedEndomorphism
    rw [← LinearMap.baseChange_comp,hJ,LinearMap.baseChange_neg,LinearMap.baseChange_id]
  exact congrArg (fun L : RealComplexification V →ₗ[ℂ] RealComplexification V => L v) h

def tangentTypeOneZero (J : V →ₗ[ℝ] V) : Submodule ℂ (RealComplexification V) :=
  (complexifiedEndomorphism J - Complex.I • LinearMap.id).ker

def tangentTypeZeroOne (J : V →ₗ[ℝ] V) : Submodule ℂ (RealComplexification V) :=
  (complexifiedEndomorphism J + Complex.I • LinearMap.id).ker

theorem mem_tangentTypeOneZero (J : V →ₗ[ℝ] V) (v : RealComplexification V) :
    v ∈ tangentTypeOneZero J ↔ complexifiedEndomorphism J v = Complex.I • v := by
  simp [tangentTypeOneZero,sub_eq_zero]

theorem mem_tangentTypeZeroOne (J : V →ₗ[ℝ] V) (v : RealComplexification V) :
    v ∈ tangentTypeZeroOne J ↔ complexifiedEndomorphism J v = -Complex.I • v := by
  simp [tangentTypeZeroOne,add_eq_zero_iff_eq_neg]

def typeOneZeroProjection (J : V →ₗ[ℝ] V) :
    RealComplexification V →ₗ[ℂ] RealComplexification V :=
  (1/2 : ℂ) • (LinearMap.id - Complex.I • complexifiedEndomorphism J)

def typeZeroOneProjection (J : V →ₗ[ℝ] V) :
    RealComplexification V →ₗ[ℂ] RealComplexification V :=
  (1/2 : ℂ) • (LinearMap.id + Complex.I • complexifiedEndomorphism J)

theorem typeOneZeroProjection_mem (J : V →ₗ[ℝ] V)
    (hJ : J.comp J = -LinearMap.id) (v : RealComplexification V) :
    typeOneZeroProjection J v ∈ tangentTypeOneZero J := by
  rw [mem_tangentTypeOneZero]
  have he : complexifiedEndomorphism J (v - Complex.I • complexifiedEndomorphism J v) =
      Complex.I • (v - Complex.I • complexifiedEndomorphism J v) := by
    simp [map_sub,map_smul,complexifiedEndomorphism_square J hJ,smul_sub,smul_smul,add_comm]
  change complexifiedEndomorphism J ((1/2 : ℂ) • (v-Complex.I • complexifiedEndomorphism J v)) = _
  rw [map_smul,he]
  exact smul_comm _ _ _

theorem typeZeroOneProjection_mem (J : V →ₗ[ℝ] V)
    (hJ : J.comp J = -LinearMap.id) (v : RealComplexification V) :
    typeZeroOneProjection J v ∈ tangentTypeZeroOne J := by
  rw [mem_tangentTypeZeroOne]
  have he : complexifiedEndomorphism J (v + Complex.I • complexifiedEndomorphism J v) =
      -Complex.I • (v + Complex.I • complexifiedEndomorphism J v) := by
    simp [map_add,map_smul,complexifiedEndomorphism_square J hJ,smul_add,smul_smul,add_comm]
  change complexifiedEndomorphism J ((1/2 : ℂ) • (v+Complex.I • complexifiedEndomorphism J v)) = _
  rw [map_smul,he]
  exact smul_comm _ _ _

theorem type_projections_sum (J : V →ₗ[ℝ] V) (v : RealComplexification V) :
    typeOneZeroProjection J v + typeZeroOneProjection J v = v := by
  change (1/2 : ℂ) • (v-Complex.I • complexifiedEndomorphism J v) +
    (1/2 : ℂ) • (v+Complex.I • complexifiedEndomorphism J v) = v
  module

/-- The two actual eigenspaces span the genuine tensor-product complexification. -/
theorem complexified_tangent_type_decomposition (J : V →ₗ[ℝ] V)
    (hJ : J.comp J = -LinearMap.id) (v : RealComplexification V) :
    ∃ v₁₀ ∈ tangentTypeOneZero J, ∃ v₀₁ ∈ tangentTypeZeroOne J, v = v₁₀+v₀₁ :=
  ⟨typeOneZeroProjection J v,typeOneZeroProjection_mem J hJ v,
    typeZeroOneProjection J v,typeZeroOneProjection_mem J hJ v,(type_projections_sum J v).symm⟩

end CodexAIGC.Voisin.Ch02
