import CodexAIGCRealHodgeStructure
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Actual scalar extension for arbitrary coefficient rings mapping to the
reals. The comparison is the canonical associativity/cancellation map;
original coefficient modules, including their torsion, are retained. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CoefficientRealification
variable (R : Type*) [CommRing R] [Algebra R ℝ]

abbrev Carrier (V : Type*) [AddCommGroup V] [Module R V] := ℝ ⊗[R] V

variable {R} {V U : Type*} [AddCommGroup V] [Module R V]
  [AddCommGroup U] [Module R U]
variable [Algebra R ℂ] [IsScalarTower R ℝ ℂ]

def complexEquiv :
    RealComplexification.Carrier (Carrier R V) ≃ₗ[ℂ] ℂ ⊗[R] V :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange R ℝ ℂ ℂ V

@[simp] theorem complexEquiv_tmul (z : ℂ) (r : ℝ) (v : V) :
    complexEquiv (z ⊗ₜ[ℝ] (r ⊗ₜ[R] v))=(r • z) ⊗ₜ[R] v := rfl

@[simp] theorem complexEquiv_symm_tmul (z : ℂ) (v : V) :
    complexEquiv.symm (z ⊗ₜ[R] v)=z ⊗ₜ[ℝ] (1 ⊗ₜ[R] v) := rfl

def conj : (ℂ ⊗[R] V) ≃ₛₗ[starRingEnd ℂ] ℂ ⊗[R] V :=
  complexEquiv.symm.trans (RealComplexification.conj.trans complexEquiv)

@[simp] theorem conj_tmul (z : ℂ) (v : V) :
    conj (z ⊗ₜ[R] v)=star z ⊗ₜ[R] v := by
  simp [conj]

@[simp] theorem conj_conj (x : ℂ ⊗[R] V) : conj (conj x)=x := by
  simp [conj]

theorem complexEquiv_conj (x : RealComplexification.Carrier (Carrier R V)) :
    complexEquiv (RealComplexification.conj x)=conj (complexEquiv x) := by
  simp [conj]

theorem complexEquiv_naturality (f : V →ₗ[R] U)
    (x : RealComplexification.Carrier (Carrier R V)) :
    complexEquiv ((f.baseChange ℝ).baseChange ℂ x)=
      f.baseChange ℂ (complexEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z v =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [TensorProduct.tmul_add,map_add,hv,hw]
    | tmul r v => simp

@[simp] theorem baseChange_conj (f : V →ₗ[R] U) (x : ℂ ⊗[R] V) :
    f.baseChange ℂ (conj x)=conj (f.baseChange ℂ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v => simp
  | add x y hx hy => simp only [map_add,hx,hy]

end CodexAIGC.MixedHodge.CoefficientRealification
