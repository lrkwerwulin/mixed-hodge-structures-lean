import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic

noncomputable section
open scoped TensorProduct

namespace CodexAIGC.MixedHodge.Complexification

abbrev Carrier (V : Type*) [AddCommGroup V] [Module ℚ V] := ℂ ⊗[ℚ] V

variable {V U : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] [Module ℚ U]

def conjLinear : Carrier V →ₗ[ℚ] Carrier V :=
  TensorProduct.map (Complex.conjAe.toLinearMap.restrictScalars ℚ) LinearMap.id

@[simp] theorem conjLinear_tmul (z : ℂ) (v : V) :
    conjLinear (z ⊗ₜ[ℚ] v) = star z ⊗ₜ[ℚ] v := rfl

@[simp] theorem conjLinear_conjLinear (x : Carrier V) :
    conjLinear (conjLinear x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [conjLinear]
  | tmul z v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem conjLinear_smul (z : ℂ) (x : Carrier V) :
    conjLinear (z • x) = star z • conjLinear x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul w v =>
    rw [TensorProduct.smul_tmul', conjLinear_tmul, conjLinear_tmul, TensorProduct.smul_tmul']
    congr 1
    simp only [smul_eq_mul, star_mul, mul_comm]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

def conj : Carrier V ≃ₛₗ[starRingEnd ℂ] Carrier V where
  toFun := conjLinear
  invFun := conjLinear
  left_inv := conjLinear_conjLinear
  right_inv := conjLinear_conjLinear
  map_add' := conjLinear.map_add
  map_smul' := conjLinear_smul

@[simp] theorem conj_tmul (z : ℂ) (v : V) :
    conj (z ⊗ₜ[ℚ] v) = star z ⊗ₜ[ℚ] v := rfl

@[simp] theorem conj_conj (x : Carrier V) : conj (conj x) = x :=
  conjLinear_conjLinear x

theorem conj_smul (z : ℂ) (x : Carrier V) : conj (z • x) = star z • conj x :=
  conjLinear_smul z x

def conjSubmodule (P : Submodule ℂ (Carrier V)) : Submodule ℂ (Carrier V) :=
  P.map conj.toLinearMap

@[simp] theorem mem_conjSubmodule (P : Submodule ℂ (Carrier V)) (x : Carrier V) :
    x ∈ conjSubmodule P ↔ conj x ∈ P := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨conj x, hx, conj_conj x⟩

@[simp] theorem conjSubmodule_conjSubmodule (P : Submodule ℂ (Carrier V)) :
    conjSubmodule (conjSubmodule P) = P := by
  ext x
  simp

@[simp] theorem conjSubmodule_inf (P Q : Submodule ℂ (Carrier V)) :
    conjSubmodule (P ⊓ Q) = conjSubmodule P ⊓ conjSubmodule Q := by
  ext x
  simp

@[simp] theorem conjSubmodule_sup (P Q : Submodule ℂ (Carrier V)) :
    conjSubmodule (P ⊔ Q) = conjSubmodule P ⊔ conjSubmodule Q :=
  Submodule.map_sup P Q conj.toLinearMap

@[simp] theorem conjSubmodule_bot :
    conjSubmodule (⊥ : Submodule ℂ (Carrier V)) = ⊥ := by
  ext x
  simp

@[simp] theorem conjSubmodule_top :
    conjSubmodule (⊤ : Submodule ℂ (Carrier V)) = ⊤ := by
  ext x
  simp

@[simp] theorem baseChange_conj (f : V →ₗ[ℚ] U) (x : Carrier V) :
    f.baseChange ℂ (conj x) = conj (f.baseChange ℂ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp] theorem conjSubmodule_baseChange (P : Submodule ℚ V) :
    conjSubmodule (P.baseChange ℂ) = P.baseChange ℂ := by
  ext x
  rw [mem_conjSubmodule]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨conj y, by simpa using congrArg conj hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨conj y, baseChange_conj P.subtype y⟩

@[simp] theorem conjSubmodule_iSup {ι : Sort*} (P : ι → Submodule ℂ (Carrier V)) :
    conjSubmodule (⨆ i, P i) = ⨆ i, conjSubmodule (P i) :=
  Submodule.map_iSup conj.toLinearMap P

@[simp] theorem conjSubmodule_map (f : V →ₗ[ℚ] U) (P : Submodule ℂ (Carrier V)) :
    conjSubmodule (P.map (f.baseChange ℂ)) =
      (conjSubmodule P).map (f.baseChange ℂ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := (mem_conjSubmodule _ _).mp hx
    refine ⟨conj y, (mem_conjSubmodule _ _).mpr (by simpa using hy), ?_⟩
    simpa using congrArg conj hxy
  · rintro ⟨y, hy, rfl⟩
    apply (mem_conjSubmodule _ _).mpr
    exact ⟨conj y, (mem_conjSubmodule _ _).mp hy, baseChange_conj f y⟩

/-- Scalar extension commutes with the image of a rational linear map. -/
theorem baseChange_map (f : V →ₗ[ℚ] U) (P : Submodule ℚ V) :
    (P.map f).baseChange ℂ = (P.baseChange ℂ).map (f.baseChange ℂ) := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext x
  constructor
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨1 ⊗ₜ[ℚ] v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨f v, ⟨v, hv, rfl⟩, rfl⟩

end CodexAIGC.MixedHodge.Complexification






