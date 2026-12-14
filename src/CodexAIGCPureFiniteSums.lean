import CodexAIGCPureMorphisms
import CodexAIGCTateTwist
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Order.Bounds.Basic
noncomputable section
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
open Complexification
namespace PureFiniteSums
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, FiniteDimensional ℚ (V i)]

def complexEquiv : Carrier (∀ i, V i) ≃ₗ[ℂ] ∀ i, Carrier (V i) :=
  TensorProduct.piRight ℚ ℂ ℂ V

omit [∀ i, FiniteDimensional ℚ (V i)] in
@[simp] theorem complexEquiv_tmul (z : ℂ) (v : ∀ i, V i) (i : ι) :
    complexEquiv (z ⊗ₜ[ℚ] v) i = z ⊗ₜ[ℚ] v i := by simp [complexEquiv, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]

omit [∀ i, FiniteDimensional ℚ (V i)] in
theorem complexEquiv_conj (x : Carrier (∀ i, V i)) (i : ι) :
    complexEquiv (conj x) i = conj (complexEquiv x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul z v => simp

def coordinateSubmodule (P : ∀ i, Submodule ℂ (Carrier (V i))) :
    Submodule ℂ (∀ i, Carrier (V i)) := Submodule.pi Set.univ P

omit [Fintype ι] [DecidableEq ι] [∀ i, FiniteDimensional ℚ (V i)] in
@[simp] theorem mem_coordinateSubmodule (P : ∀ i, Submodule ℂ (Carrier (V i)))
    (x : ∀ i, Carrier (V i)) : x ∈ coordinateSubmodule P ↔ ∀ i, x i ∈ P i := by
  simp [coordinateSubmodule, Submodule.mem_pi]

def hodge (H : ∀ i, DecreasingFiltration ℂ (Carrier (V i))) :
    DecreasingFiltration ℂ (Carrier (∀ i, V i)) where
  step p := (coordinateSubmodule (fun i => (H i).step p)).comap (complexEquiv (V := V)).toLinearMap
  antitone := by
    intro p q hpq x hx
    simp only [Submodule.mem_comap, mem_coordinateSubmodule] at hx ⊢
    intro i
    exact (H i).antitone hpq (hx i)
  bounded := by
    choose a b ha hb using fun i => (H i).bounded
    obtain ⟨lo, hlo⟩ := (Set.finite_range a).bddBelow
    obtain ⟨hi, hhi⟩ := (Set.finite_range b).bddAbove
    refine ⟨lo, hi, ?_, ?_⟩
    · apply top_unique
      intro x hx
      simp only [Submodule.mem_comap, mem_coordinateSubmodule]
      change ∀ i, complexEquiv x i ∈ (H i).step lo
      intro i
      have hle := (H i).antitone (hlo (Set.mem_range_self i))
      rw [ha i] at hle
      exact hle Submodule.mem_top
    · apply bot_unique
      intro x hx
      simp only [Submodule.mem_comap, mem_coordinateSubmodule] at hx
      apply complexEquiv.injective
      ext i
      have hle := (H i).antitone (hhi (Set.mem_range_self i))
      rw [hb i] at hle
      exact hle (hx i)

omit [∀ i, FiniteDimensional ℚ (V i)] in
@[simp] theorem mem_hodge_step (H : ∀ i, DecreasingFiltration ℂ (Carrier (V i)))
    (p : ℤ) (x : Carrier (∀ i, V i)) :
    x ∈ (hodge H).step p ↔ ∀ i, complexEquiv x i ∈ (H i).step p := by simp [hodge]


def pure {k : ℤ} (H : ∀ i, PureHodgeStructure (V i) k) :
    PureHodgeStructure (∀ i, V i) k where
  hodge := hodge (fun i => (H i).hodge)
  opposed := by
    intro p
    apply IsCompl.mk
    · rw [Submodule.disjoint_def]
      intro x hx hy
      apply complexEquiv.injective
      ext i
      have hi := (mem_hodge_step _ _ _).mp hx i
      have hj := (mem_hodge_step _ _ _).mp ((mem_conjSubmodule _ _).mp hy) i
      rw [complexEquiv_conj] at hj
      have hj' := (mem_conjSubmodule _ _).mpr hj
      exact (Submodule.disjoint_def.mp ((H i).opposed p).disjoint) _ hi hj'
    · rw [codisjoint_iff, eq_top_iff]
      intro x hx
      have hi (i : ι) : ∃ a ∈ (H i).hodge.step p,
          ∃ b ∈ conjSubmodule ((H i).hodge.step (k-p+1)), a+b=complexEquiv x i := by
        have hmem : complexEquiv x i ∈ (H i).hodge.step p ⊔
            conjSubmodule ((H i).hodge.step (k-p+1)) := by
          rw [((H i).opposed p).sup_eq_top]
          trivial
        exact Submodule.mem_sup.mp hmem
      choose a ha b hb hab using hi
      refine Submodule.mem_sup.mpr ⟨complexEquiv.symm a, ?_, complexEquiv.symm b, ?_, ?_⟩
      · rw [mem_hodge_step]
        simpa using ha
      · rw [mem_conjSubmodule, mem_hodge_step]
        intro i
        rw [complexEquiv_conj, LinearEquiv.apply_symm_apply]
        exact (mem_conjSubmodule _ _).mp (hb i)
      · apply complexEquiv.injective
        ext i
        simpa using hab i

@[simp] theorem pure_hodge_step {k : ℤ} (H : ∀ i, PureHodgeStructure (V i) k) (p : ℤ) :
    (pure H).hodge.step p =
      (coordinateSubmodule (fun i => (H i).hodge.step p)).comap (complexEquiv (V := V)).toLinearMap := rfl

instance directSumFiniteDimensional : FiniteDimensional ℚ (⨁ i, V i) :=
  FiniteDimensional.of_injective (DirectSum.linearEquivFunOnFintype ℚ ι V).toLinearMap
    (DirectSum.linearEquivFunOnFintype ℚ ι V).injective

def directSumPure {k : ℤ} (H : ∀ i, PureHodgeStructure (V i) k) :
    PureHodgeStructure (⨁ i, V i) k :=
  (pure H).transport (DirectSum.linearEquivFunOnFintype ℚ ι V)

def directSumComplexEquiv : Carrier (⨁ i, V i) ≃ₗ[ℂ] ⨁ i, Carrier (V i) :=
  ((DirectSum.linearEquivFunOnFintype ℚ ι V).baseChange ℚ ℂ _ _).trans
    ((complexEquiv (V := V)).trans
      (DirectSum.linearEquivFunOnFintype ℂ ι (fun i => Carrier (V i))).symm)

@[simp] theorem directSumPure_hodge_coordinate {k : ℤ}
    (H : ∀ i, PureHodgeStructure (V i) k) (p : ℤ) (x : Carrier (⨁ i, V i)) :
    x ∈ (directSumPure H).hodge.step p ↔
      ∀ i, directSumComplexEquiv x i ∈ (H i).hodge.step p := by
  simp only [directSumPure, PureHodgeStructure.transport_hodge_step,
    Submodule.mem_comap, pure_hodge_step, mem_coordinateSubmodule]
  rfl
end PureFiniteSums
end CodexAIGC.MixedHodge