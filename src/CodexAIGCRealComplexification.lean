import CodexAIGCComplexification

/-! Genuine scalar extension from real vector spaces, with its canonical
complex conjugation. No rational structure is assumed on the real space. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.RealComplexification
abbrev Carrier (V : Type*) [AddCommGroup V] [Module ℝ V] := ℂ ⊗[ℝ] V

variable {V U : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup U] [Module ℝ U]

def conjLinear : Carrier V →ₗ[ℝ] Carrier V :=
  TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id

@[simp] theorem conjLinear_tmul (z : ℂ) (v : V) :
    conjLinear (z ⊗ₜ[ℝ] v)=star z ⊗ₜ[ℝ] v := rfl

@[simp] theorem conjLinear_conjLinear (x : Carrier V) :
    conjLinear (conjLinear x)=x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [conjLinear]
  | tmul z v => simp
  | add x y hx hy => simp only [map_add,hx,hy]

theorem conjLinear_smul (z : ℂ) (x : Carrier V) :
    conjLinear (z • x)=star z • conjLinear x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul w v =>
    rw [TensorProduct.smul_tmul',conjLinear_tmul,conjLinear_tmul,TensorProduct.smul_tmul']
    congr 1
    simp only [smul_eq_mul,star_mul,mul_comm]
  | add x y hx hy => simp only [smul_add,map_add,hx,hy]

def conj : Carrier V ≃ₛₗ[starRingEnd ℂ] Carrier V where
  toFun := conjLinear
  invFun := conjLinear
  left_inv := conjLinear_conjLinear
  right_inv := conjLinear_conjLinear
  map_add' := conjLinear.map_add
  map_smul' := conjLinear_smul

@[simp] theorem conj_tmul (z : ℂ) (v : V) :
    conj (z ⊗ₜ[ℝ] v)=star z ⊗ₜ[ℝ] v := rfl

@[simp] theorem conj_conj (x : Carrier V) : conj (conj x)=x := conjLinear_conjLinear x

def conjSubmodule (P : Submodule ℂ (Carrier V)) : Submodule ℂ (Carrier V) :=
  P.map conj.toLinearMap

@[simp] theorem mem_conjSubmodule (P : Submodule ℂ (Carrier V)) (x : Carrier V) :
    x ∈ conjSubmodule P ↔ conj x ∈ P := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · intro hx
    exact ⟨conj x,hx,conj_conj x⟩

@[simp] theorem conjSubmodule_conjSubmodule (P : Submodule ℂ (Carrier V)) :
    conjSubmodule (conjSubmodule P)=P := by ext x; simp

@[simp] theorem conjSubmodule_inf (P Q : Submodule ℂ (Carrier V)) :
    conjSubmodule (P ⊓ Q)=conjSubmodule P ⊓ conjSubmodule Q := by ext x; simp

@[simp] theorem conjSubmodule_sup (P Q : Submodule ℂ (Carrier V)) :
    conjSubmodule (P ⊔ Q)=conjSubmodule P ⊔ conjSubmodule Q :=
  Submodule.map_sup P Q conj.toLinearMap

@[simp] theorem conjSubmodule_iSup {ι : Sort*} (P : ι → Submodule ℂ (Carrier V)) :
    conjSubmodule (⨆ i,P i)=⨆ i,conjSubmodule (P i) :=
  Submodule.map_iSup conj.toLinearMap P

@[simp] theorem conjSubmodule_bot : conjSubmodule (⊥ : Submodule ℂ (Carrier V))=⊥ := by
  ext x
  simp

@[simp] theorem conjSubmodule_top : conjSubmodule (⊤ : Submodule ℂ (Carrier V))=⊤ := by
  ext x
  simp

@[simp] theorem baseChange_conj (f : V →ₗ[ℝ] U) (x : Carrier V) :
    f.baseChange ℂ (conj x)=conj (f.baseChange ℂ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v => simp
  | add x y hx hy => simp only [map_add,hx,hy]

end CodexAIGC.MixedHodge.RealComplexification
