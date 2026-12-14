import CodexAIGCFieldMixedTensorHelpers
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
namespace FieldDual
open FieldComplexification FieldTensor
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
@[simp] theorem star_coefficient (a : K) : star (algebraMap K ℂ a)=algebraMap K ℂ a := by
  rw [IsScalarTower.algebraMap_apply K ℝ ℂ]
  simp

def dualComplexificationEquiv : Carrier (K:=K) (Module.Dual K V) ≃ₗ[ℂ] Module.Dual ℂ (Carrier (K:=K) V) :=
  (TensorProduct.isBaseChange K V ℂ).toDualBaseChange

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem dualComplexificationEquiv_tmul_apply (z w : ℂ) (f : Module.Dual K V) (v : V) :
    dualComplexificationEquiv (z ⊗ₜ[K] f) (w ⊗ₜ[K] v) = z*w*algebraMap K ℂ (f v) := by
  rw [show w ⊗ₜ[K] v = w • (1 ⊗ₜ[K] v) by rw [TensorProduct.smul_tmul']; simp]
  rw [map_smul]
  have h := (TensorProduct.isBaseChange K V ℂ).toDualBaseChange_tmul z f v
  change dualComplexificationEquiv (z ⊗ₜ[K] f) (1 ⊗ₜ[K] v) = _ at h
  rw [h]
  simp [mul_left_comm, mul_assoc]


theorem dualComplexificationEquiv_conjugation (a : Carrier (K:=K) (Module.Dual K V)) (x : Carrier (K:=K) V) :
    dualComplexificationEquiv (conj a) x = star (dualComplexificationEquiv a (conj x)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z f =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [mul_assoc]
    | add x y hx hy => simp only [map_add, hx, hy, star_add]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, star_add]


omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem dualComplexificationEquiv_naturality (f : V →ₗ[K] U)
    (a : Carrier (K:=K) (Module.Dual K U)) (x : Carrier (K:=K) V) :
    dualComplexificationEquiv (f.dualMap.baseChange ℂ a) x =
      dualComplexificationEquiv a (f.baseChange ℂ x) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z g =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul w v => simp [LinearMap.dualMap_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]


def fieldDualAnnihilator (P : Submodule ℂ (Carrier (K:=K) V)) :
    Submodule ℂ (Carrier (K:=K) (Module.Dual K V)) :=
  P.dualAnnihilator.comap dualComplexificationEquiv.toLinearMap

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
@[simp] theorem mem_fieldDualAnnihilator (P : Submodule ℂ (Carrier (K:=K) V))
    (a : Carrier (K:=K) (Module.Dual K V)) :
    a ∈ fieldDualAnnihilator P ↔ ∀ x ∈ P, dualComplexificationEquiv a x = 0 :=
  Submodule.mem_dualAnnihilator (dualComplexificationEquiv a)

theorem fieldDualAnnihilator_conjugate (P : Submodule ℂ (Carrier (K:=K) V)) :
    conjSubmodule (fieldDualAnnihilator P) = fieldDualAnnihilator (conjSubmodule P) := by
  ext a
  rw [mem_conjSubmodule, mem_fieldDualAnnihilator, mem_fieldDualAnnihilator]
  constructor
  · intro h x hx
    have hh := h (conj x) ((mem_conjSubmodule P x).mp hx)
    rw [dualComplexificationEquiv_conjugation, conj_conj] at hh
    exact star_eq_zero.mp hh
  · intro h x hx
    rw [dualComplexificationEquiv_conjugation]
    have hh := h (conj x) ((mem_conjSubmodule P (conj x)).mpr (by simpa using hx))
    rw [hh, star_zero]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem fieldDualAnnihilator_isCompl {P Q : Submodule ℂ (Carrier (K:=K) V)} (h : IsCompl P Q) :
    IsCompl (fieldDualAnnihilator P) (fieldDualAnnihilator Q) := by
  have hd := Subspace.isCompl_dualAnnihilator h
  let o := Submodule.orderIsoMapComap (dualComplexificationEquiv (K:=K) (V := V))
  change IsCompl (o.symm P.dualAnnihilator) (o.symm Q.dualAnnihilator)
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [← o.symm.map_inf, hd.inf_eq_bot, o.symm.map_bot]
  · rw [← o.symm.map_sup, hd.sup_eq_top, o.symm.map_top]


end FieldDual
open FieldComplexification FieldDual
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
namespace FieldPureHodgeStructure
variable {k : ℤ}


def dualHodge (H : FieldPureHodgeStructure K V k) :
    DecreasingFiltration ℂ (Carrier (K:=K) (Module.Dual K V)) where
  step p := fieldDualAnnihilator (H.hodge.step (1-p))
  antitone := by
    intro p q hpq
    exact Submodule.comap_mono (Submodule.dualAnnihilator_anti (H.hodge.antitone (by omega)))
  bounded := by
    obtain ⟨a,b,ha,hb⟩ := H.hodge.bounded
    refine ⟨1-b,1-a,?_,?_⟩
    · simp [fieldDualAnnihilator, hb]
    · simp [fieldDualAnnihilator, ha, LinearEquiv.ker]


def dual (H : FieldPureHodgeStructure K V k) : FieldPureHodgeStructure K (Module.Dual K V) (-k) where
  hodge := H.dualHodge
  opposed := by
    intro p
    change IsCompl (fieldDualAnnihilator (H.hodge.step (1-p)))
      (conjSubmodule (fieldDualAnnihilator (H.hodge.step (1-(-k-p+1)))))
    rw [fieldDualAnnihilator_conjugate]
    have hi : 1-(-k-p+1) = k-(1-p)+1 := by omega
    rw [hi]
    exact fieldDualAnnihilator_isCompl (H.opposed (1-p))

@[simp] theorem dual_hodge_step (H : FieldPureHodgeStructure K V k) (p : ℤ) :
    H.dual.hodge.step p = fieldDualAnnihilator (H.hodge.step (1-p)) := rfl

def reweight {j : ℤ} (H : FieldPureHodgeStructure K V k) (h : k=j) : FieldPureHodgeStructure K V j := h ▸ H
@[simp] theorem reweight_hodge_step {j : ℤ} (H : FieldPureHodgeStructure K V k) (h : k=j) (p : ℤ) :
    (H.reweight h).hodge.step p=H.hodge.step p := by subst j; rfl
@[simp] theorem transport_hodge_step (H : FieldPureHodgeStructure K U k) (e : V ≃ₗ[K] U) (p : ℤ) :
    (H.transport e).hodge.step p=(H.hodge.step p).comap (e.toLinearMap.baseChange ℂ) := rfl
end FieldPureHodgeStructure
end CodexAIGC.MixedHodge