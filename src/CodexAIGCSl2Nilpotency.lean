import CodexAIGCSl2Representation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module

/-! Unconditional nilpotency of both root operators in every finite-dimensional
real sl2 module.  The proof uses finite-dimensionality of End(V), and does not
assume diagonalization, a real eigenvector, or complete reducibility. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

 theorem commutator_mul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (H X Y : Module.End K V) : ⁅H,X*Y⁆ = ⁅H,X⁆*Y + X*⁅H,Y⁆ := by
  simp only [Ring.lie_def,mul_sub,sub_mul,mul_assoc]
  abel

 theorem commutator_power {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (H E : Module.End K V) (c : K) (h : ⁅H,E⁆=c • E) (n : ℕ) :
    ⁅H,E^n⁆ = ((n:K)*c) • E^n := by
  induction n with
  | zero => simp [Ring.lie_def]
  | succ n ih =>
    rw [pow_succ,commutator_mul,ih,h,smul_mul_assoc,mul_smul_comm,← add_smul]
    simp only [Nat.cast_add,Nat.cast_one]
    congr 1
    ring

 theorem isNilpotent_of_commutator_eq_smul {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (H E : Module.End K V) (c : K) (hc : c≠0) (h : ⁅H,E⁆=c • E) : IsNilpotent E := by
  by_contra hnil
  have hne : ∀ n : ℕ, E^n≠0 := fun n hn => hnil ⟨n,hn⟩
  have hi : Function.Injective (fun n : ℕ => (n:K)*c) := by
    intro i j hij
    exact Nat.cast_injective (mul_right_cancel₀ hc hij)
  have hli : LinearIndependent K (fun n : ℕ => E^n) :=
    (LieAlgebra.ad K (Module.End K V) H).eigenvectors_linearIndependent'
      (fun n : ℕ => (n:K)*c) hi (fun n => E^n) (fun n =>
        ⟨Module.End.mem_eigenspace_iff.mpr (commutator_power H E c h n),hne n⟩)
  letI : Finite ℕ := hli.finite
  exact (Set.infinite_univ : Set.Infinite (Set.univ : Set ℕ)) (Set.toFinite _)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

 theorem book_raising_isNilpotent : IsNilpotent (LieModule.toEnd ℝ RealSl2 V ell) := by
  let ρ := LieModule.toEnd ℝ RealSl2 V
  apply isNilpotent_of_commutator_eq_smul (ρ (-b)) (ρ ell) (-2:ℝ) (by norm_num)
  have h := congrArg ρ (bookBasis_triple.lie_lie_smul_f (R := ℝ))
  simpa only [LieHom.map_lie,map_neg,map_smul,neg_smul] using h

 theorem book_lowering_isNilpotent : IsNilpotent (LieModule.toEnd ℝ RealSl2 V lambda) := by
  let ρ := LieModule.toEnd ℝ RealSl2 V
  apply isNilpotent_of_commutator_eq_smul (ρ (-b)) (ρ lambda) (2:ℝ) (by norm_num)
  have h := congrArg ρ (bookBasis_triple.lie_h_e_smul (R := ℝ))
  simpa only [LieHom.map_lie,map_smul] using h

end CodexAIGC.MixedHodge.Sl2Lefschetz
