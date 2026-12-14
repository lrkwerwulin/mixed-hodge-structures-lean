import CodexAIGCHardLefschetzPrimitiveChains
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Primitive-chain spanning is derived from finite dimension and the
opposite-degree power isomorphisms. No splitting is supplied as data. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

def chainSpan (G : HardLefschetzOperator D L) : Submodule ℝ V :=
  ⨆ m : ℕ, ⨆ j : ℕ, G.chainSpace m j

theorem primitive_le_chainSpan (G : HardLefschetzOperator D L) (m : ℕ) :
    G.primitive m ≤ G.chainSpan := by
  intro x hx
  change x ∈ ⨆ m : ℕ, ⨆ j : ℕ, G.chainSpace m j
  apply Submodule.mem_iSup_of_mem m
  apply Submodule.mem_iSup_of_mem 0
  exact ⟨⟨x, hx⟩, by simp⟩

theorem chainSpan_map_le (G : HardLefschetzOperator D L) :
    G.chainSpan.map L ≤ G.chainSpan := by
  rw [chainSpan, Submodule.map_iSup]
  apply iSup_le
  intro m
  rw [Submodule.map_iSup]
  apply iSup_le
  intro j
  rintro _ ⟨y, ⟨x, rfl⟩, rfl⟩
  apply Submodule.mem_iSup_of_mem m
  apply Submodule.mem_iSup_of_mem (j + 1)
  exact ⟨x, by simp [chainMap, pow_succ', Module.End.mul_apply]⟩

theorem chainSpan_power_mem (G : HardLefschetzOperator D L) (j : ℕ)
    {x : V} (hx : x ∈ G.chainSpan) : (L ^ j) x ∈ G.chainSpan := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have h := G.chainSpan_map_le ⟨(L ^ j) x, ih, rfl⟩
    simpa only [pow_succ', Module.End.mul_apply] using h

variable [FiniteDimensional ℝ V]

theorem graded_support_finite (G : HardLefschetzOperator D L) :
    Set.Finite {k : ℤ | D k ≠ ⊥} :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep G.internal.submodule_iSupIndep

theorem exists_negative_degree_bound (G : HardLefschetzOperator D L) :
    ∃ N : ℕ, ∀ m > N, D (-(m : ℤ)) = ⊥ := by
  obtain ⟨a, ha⟩ := G.graded_support_finite.bddBelow
  refine ⟨a.natAbs, ?_⟩
  intro m hm
  by_contra hn
  have h := ha hn
  cases a <;> simp_all <;> omega

theorem negative_degree_le_chainSpan (G : HardLefschetzOperator D L) (m : ℕ) :
    D (-(m : ℤ)) ≤ G.chainSpan := by
  apply Nat.strong_decreasing_induction
    (P := fun m => D (-(m : ℤ)) ≤ G.chainSpan) ?_ ?_ m
  · obtain ⟨N, hN⟩ := G.exists_negative_degree_bound
    exact ⟨N, fun m hm => by rw [hN m hm]; exact bot_le⟩
  · intro n ih x hx
    obtain ⟨p, hp, y, hy, rfl⟩ := G.primitive_previousImage_decompose n hx
    apply Submodule.add_mem
    · exact G.primitive_le_chainSpan n hp
    · obtain ⟨u, hu, rfl⟩ := hy
      have hu' : u ∈ D (-((n + 2 : ℕ) : ℤ)) := by
        change u ∈ D (-(n : ℤ) - 2) at hu
        simpa only [Nat.cast_add, Nat.cast_ofNat, neg_add, sub_eq_add_neg] using hu
      exact G.chainSpan_map_le ⟨u, ih (n + 2) (by omega) hu', rfl⟩

theorem positive_degree_le_chainSpan (G : HardLefschetzOperator D L) (m : ℕ) :
    D (m : ℤ) ≤ G.chainSpan := by
  intro x hx
  let y := (G.powerEquiv m).symm ⟨x, hx⟩
  have hy : (y : V) ∈ G.chainSpan := G.negative_degree_le_chainSpan m y.property
  have hp := G.chainSpan_power_mem m hy
  rw [G.power_inverse_apply] at hp
  exact hp

theorem chainSpan_eq_top (G : HardLefschetzOperator D L) : G.chainSpan = ⊤ := by
  apply top_unique
  rw [← G.internal.submodule_iSup_eq_top]
  apply iSup_le
  intro k
  cases k with
  | ofNat n => exact G.positive_degree_le_chainSpan n
  | negSucc n =>
      have hi : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      rw [hi]
      exact G.negative_degree_le_chainSpan (n + 1)

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator

