import Mathlib.Algebra.Lie.Sl2
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Source 1.22(c,d), primitive-string statements.  The book's basis is
`b = -h`, `lambda = e`, `ell = f` in mathlib's convention.  In particular
the book's primitive weights are nonpositive, not nonnegative.  This file
does not assert the full decomposition or integration to the Lie group. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz

variable {L V : Type*} [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℝ V] [LieRingModule L V] [LieModule ℝ L V]

def raising (f : L) : Module.End ℝ V := LieModule.toEnd ℝ L V f

def lowering (e : L) : Module.End ℝ V := LieModule.toEnd ℝ L V e

def grading (h : L) : Module.End ℝ V := -(LieModule.toEnd ℝ L V h)

def primitiveSpace (e : L) : Submodule ℝ V := (lowering (V := V) e).ker

def weightSpace (h : L) (μ : ℝ) : Submodule ℝ V := (grading (V := V) h).eigenspace μ

structure PrimitiveWeightVector (h e : L) (w : V) (μ : ℝ) : Prop where
  ne_zero : w ≠ 0
  primitive : lowering e w=0
  weight : grading h w=μ • w

namespace PrimitiveWeightVector
variable {h e f : L} {w : V} {μ : ℝ}

theorem mem_primitiveSpace (P : PrimitiveWeightVector h e w μ) : w ∈ primitiveSpace e :=
  P.primitive

theorem mem_weightSpace (P : PrimitiveWeightVector h e w μ) : w ∈ weightSpace h μ :=
  Module.End.mem_eigenspace_iff.mpr P.weight

def mathlibWitness (P : PrimitiveWeightVector h e w μ) (t : IsSl2Triple h e f) :
    t.HasPrimitiveVectorWith w (-μ) where
  ne_zero := P.ne_zero
  lie_e := P.primitive
  lie_h := by
    have hw := P.weight
    change -(⁅h,w⁆)=μ • w at hw
    exact (neg_eq_iff_eq_neg.mp hw).trans (by simp)

theorem raising_weight (P : PrimitiveWeightVector h e w μ) (t : IsSl2Triple h e f) (n : ℕ) :
    grading h (((raising f)^n) w) = (μ+2*(n:ℝ)) • (((raising f)^n) w) := by
  change -(⁅h,((LieModule.toEnd ℝ L V f)^n) w⁆) = _
  rw [(P.mathlibWitness t).lie_h_pow_toEnd_f,← neg_smul]
  congr 1
  ring

theorem lowering_raising_succ (P : PrimitiveWeightVector h e w μ)
    (t : IsSl2Triple h e f) (n : ℕ) :
    lowering e (((raising f)^(n+1)) w) =
      ((n+1:ℝ)*(-μ-(n:ℝ))) • (((raising f)^n) w) :=
  (P.mathlibWitness t).lie_e_pow_succ_toEnd_f n

variable [FiniteDimensional ℝ V]

theorem weight_eq_neg_nat (P : PrimitiveWeightVector h e w μ) (t : IsSl2Triple h e f) :
    ∃ m : ℕ,μ=-(m:ℝ) := by
  obtain ⟨m,hm⟩ := (P.mathlibWitness t).exists_nat
  exact ⟨m,by linarith⟩

theorem weight_nonpos (P : PrimitiveWeightVector h e w μ) (t : IsSl2Triple h e f) : μ ≤ 0 := by
  obtain ⟨m,rfl⟩ := P.weight_eq_neg_nat t
  exact neg_nonpos.mpr (Nat.cast_nonneg m)

omit [FiniteDimensional ℝ V] in
theorem raising_ne_zero (P : PrimitiveWeightVector h e w μ) (t : IsSl2Triple h e f)
    {m n : ℕ} (hm : μ=-(m:ℝ)) (hn : n≤m) : ((raising f)^n) w ≠ 0 := by
  apply (P.mathlibWitness t).pow_toEnd_f_ne_zero_of_eq_nat (n := m) _ hn
  linarith

theorem raising_top_succ_zero (P : PrimitiveWeightVector h e w μ) (t : IsSl2Triple h e f)
    {m : ℕ} (hm : μ=-(m:ℝ)) : ((raising f)^(m+1)) w=0 := by
  apply (P.mathlibWitness t).pow_toEnd_f_eq_zero_of_eq_nat (n := m)
  linarith

theorem raising_above_top_zero (P : PrimitiveWeightVector h e w μ) (t : IsSl2Triple h e f)
    {m n : ℕ} (hm : μ=-(m:ℝ)) (hn : m<n) : ((raising f)^n) w=0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hn)
  rw [hj,show m+1+j=j+(m+1) by omega,pow_add,Module.End.mul_apply,
    P.raising_top_succ_zero t hm,map_zero]

theorem primitive_string_length (P : PrimitiveWeightVector h e w μ) (t : IsSl2Triple h e f) :
    ∃ m : ℕ,μ=-(m:ℝ) ∧ ((raising f)^m) w ≠ 0 ∧ ((raising f)^(m+1)) w=0 := by
  obtain ⟨m,hm⟩ := P.weight_eq_neg_nat t
  exact ⟨m,hm,P.raising_ne_zero t hm le_rfl,P.raising_top_succ_zero t hm⟩

end PrimitiveWeightVector
end CodexAIGC.MixedHodge.Sl2Lefschetz
