import CodexAIGCRealComplexification
import Mathlib.LinearAlgebra.TensorProduct.Submodule

/-! Real descent inside the genuine complexification C tensor R V. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.RealComplexification
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def realEmbedding (V : Type*) [AddCommGroup V] [Module ℝ V] :
    V →ₗ[ℝ] Carrier V := TensorProduct.mk ℝ ℂ V 1

@[simp] theorem realEmbedding_apply (v : V) : realEmbedding V v=(1 : ℂ) ⊗ₜ[ℝ] v := rfl

def realProjection : Carrier V →ₗ[ℝ] V :=
  TensorProduct.lift (LinearMap.smulRight Complex.reLm (LinearMap.id : V →ₗ[ℝ] V))

def imaginaryProjection : Carrier V →ₗ[ℝ] V :=
  TensorProduct.lift (LinearMap.smulRight Complex.imLm (LinearMap.id : V →ₗ[ℝ] V))

@[simp] theorem realProjection_tmul (z : ℂ) (v : V) : realProjection (z ⊗ₜ[ℝ] v)=z.re • v := rfl
@[simp] theorem imaginaryProjection_tmul (z : ℂ) (v : V) :
    imaginaryProjection (z ⊗ₜ[ℝ] v)=z.im • v := rfl

@[simp] theorem realProjection_embedding (v : V) : realProjection (realEmbedding V v)=v := by simp
@[simp] theorem imaginaryProjection_embedding (v : V) :
    imaginaryProjection (realEmbedding V v)=0 := by simp

theorem realEmbedding_injective : Function.Injective (realEmbedding V) :=
  Function.LeftInverse.injective realProjection_embedding

theorem real_imaginary_reconstruction (x : Carrier V) :
    realEmbedding V (realProjection x)+Complex.I • realEmbedding V (imaginaryProjection x)=x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,smul_add]
    calc
      realEmbedding V (realProjection x)+realEmbedding V (realProjection y)+
          (Complex.I • realEmbedding V (imaginaryProjection x)+
            Complex.I • realEmbedding V (imaginaryProjection y))=
        (realEmbedding V (realProjection x)+Complex.I • realEmbedding V (imaginaryProjection x))+
          (realEmbedding V (realProjection y)+Complex.I • realEmbedding V (imaginaryProjection y)) := by abel
      _=x+y := by rw [hx,hy]
  | tmul z v =>
    simp only [realProjection_tmul,imaginaryProjection_tmul,realEmbedding_apply,
      TensorProduct.tmul_smul,TensorProduct.smul_tmul',smul_eq_mul,Complex.real_smul,mul_one]
    rw [← TensorProduct.add_tmul]
    congr 1
    simpa only [mul_comm Complex.I] using z.re_add_im

theorem realEmbedding_realProjection (x : Carrier V) :
    realEmbedding V (realProjection x)=(1/2 : ℂ) • (x+conj x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; module
  | tmul z v =>
    simp only [realProjection_tmul,realEmbedding_apply,conj_tmul,
      TensorProduct.tmul_smul,← TensorProduct.add_tmul,TensorProduct.smul_tmul',smul_eq_mul,Complex.real_smul,mul_one]
    congr 1
    apply Complex.ext
    · simp
      ring
    · simp

theorem realEmbedding_imaginaryProjection (x : Carrier V) :
    realEmbedding V (imaginaryProjection x)=(-Complex.I/2 : ℂ) • (x-conj x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; module
  | tmul z v =>
    simp only [imaginaryProjection_tmul,realEmbedding_apply,conj_tmul,
      TensorProduct.tmul_smul,← TensorProduct.sub_tmul,TensorProduct.smul_tmul',smul_eq_mul,Complex.real_smul,mul_one]
    congr 1
    apply Complex.ext
    · simp
      ring
    · simp

def realDescent (P : Submodule ℂ (Carrier V)) : Submodule ℝ V :=
  (P.restrictScalars ℝ).comap (realEmbedding V)

theorem realProjection_mem_realDescent (P : Submodule ℂ (Carrier V))
    (hP : conjSubmodule P=P) {x : Carrier V} (hx : x ∈ P) : realProjection x ∈ realDescent P := by
  change realEmbedding V (realProjection x) ∈ P
  rw [realEmbedding_realProjection]
  apply P.smul_mem
  apply P.add_mem hx
  rw [← hP,mem_conjSubmodule]
  simpa using hx

theorem imaginaryProjection_mem_realDescent (P : Submodule ℂ (Carrier V))
    (hP : conjSubmodule P=P) {x : Carrier V} (hx : x ∈ P) :
    imaginaryProjection x ∈ realDescent P := by
  change realEmbedding V (imaginaryProjection x) ∈ P
  rw [realEmbedding_imaginaryProjection]
  apply P.smul_mem
  apply P.sub_mem hx
  rw [← hP,mem_conjSubmodule]
  simpa using hx

theorem realDescent_baseChange (P : Submodule ℂ (Carrier V)) (hP : conjSubmodule P=P) :
    (realDescent P).baseChange ℂ=P := by
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    change (realDescent P).subtype.baseChange ℂ x ∈ P
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa only [map_add] using P.add_mem hx hy
    | tmul z v =>
      have hv : realEmbedding V v.val ∈ P := v.property
      convert P.smul_mem z hv using 1
      simp [TensorProduct.smul_tmul']
  · intro x hx
    rw [← real_imaginary_reconstruction x]
    apply Submodule.add_mem
    · exact Submodule.tmul_mem_baseChange_of_mem (p := realDescent P) (A := ℂ) 1
        (realProjection_mem_realDescent P hP hx)
    · apply Submodule.smul_mem
      exact Submodule.tmul_mem_baseChange_of_mem (p := realDescent P) (A := ℂ) 1
        (imaginaryProjection_mem_realDescent P hP hx)

def realDescentComplexification (P : Submodule ℂ (Carrier V)) (hP : conjSubmodule P=P) :
    Carrier (realDescent P) ≃ₗ[ℂ] P :=
  (LinearEquiv.ofBijective ((realDescent P).toBaseChange ℂ)
    ⟨by
      intro x y h
      apply Module.Flat.lTensor_preserves_injective_linearMap (realDescent P).subtype
        Subtype.val_injective
      exact congrArg Subtype.val h,
      (realDescent P).toBaseChange_surjective ℂ⟩).trans
        (LinearEquiv.ofEq _ _ (realDescent_baseChange P hP))

end CodexAIGC.MixedHodge.RealComplexification
