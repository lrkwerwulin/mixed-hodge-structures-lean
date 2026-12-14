import CodexAIGCHardLefschetzPrimitiveSpan
import CodexAIGCIndependentNatHead

/-! Independent primitive chains in each nonpositive degree, obtained by
induction through the actual primitive splitting. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

def negativeChain (G : HardLefschetzOperator D L) (n j : ℕ) : Submodule ℝ V :=
  G.chainSpace (n + 2 * j) j

theorem negativeChain_le (G : HardLefschetzOperator D L) (n j : ℕ) :
    G.negativeChain n j ≤ D (-(n : ℤ)) := by
  have h := G.chainSpace_le_degree (n + 2 * j) j
  have hi : -((n + 2 * j : ℕ) : ℤ) + 2 * (j : ℤ) = -(n : ℤ) := by
    push_cast; ring
  rw [hi] at h
  exact h

theorem negativeChain_zero (G : HardLefschetzOperator D L) (n : ℕ) :
    G.negativeChain n 0 = G.primitive n := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    simp [chainMap]
  · intro hx
    exact ⟨⟨x, hx⟩, by simp [chainMap]⟩

theorem negativeChain_succ (G : HardLefschetzOperator D L) (n j : ℕ) :
    G.negativeChain n (j + 1) = (G.negativeChain (n + 2) j).map L := by
  have hi : n + 2 * (j + 1) = n + 2 + 2 * j := by omega
  change G.chainSpace (n + 2 * (j + 1)) (j + 1) =
    (G.chainSpace (n + 2 + 2 * j) j).map L
  rw [hi]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨G.chainMap _ j y, ⟨y, rfl⟩,
      by simp [chainMap, pow_succ', Module.End.mul_apply]⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, by simp [chainMap, pow_succ', Module.End.mul_apply]⟩

theorem raising_injective_negative_previous (G : HardLefschetzOperator D L)
    (n : ℕ) {x y : V} (hx : x ∈ D (-((n + 2 : ℕ) : ℤ)))
    (hy : y ∈ D (-((n + 2 : ℕ) : ℤ))) (he : L x = L y) : x = y := by
  apply G.power_injective_on (n + 2) hx hy
  have h := congrArg (fun v : V => (L ^ (n + 1)) v) he
  simpa only [show n + 2 = (n + 1) + 1 by omega,
    pow_succ, Module.End.mul_apply] using h

variable [FiniteDimensional ℝ V]

theorem negativeChains_independent_and_span (G : HardLefschetzOperator D L)
    (n : ℕ) : iSupIndep (G.negativeChain n) ∧
      (⨆ j : ℕ, G.negativeChain n j) = D (-(n : ℤ)) := by
  apply Nat.strong_decreasing_induction
    (P := fun n => iSupIndep (G.negativeChain n) ∧
      (⨆ j : ℕ, G.negativeChain n j) = D (-(n : ℤ))) ?_ ?_ n
  · obtain ⟨N, hN⟩ := G.exists_negative_degree_bound
    refine ⟨N, fun n hn => ?_⟩
    have hz (j : ℕ) : G.negativeChain n j = ⊥ :=
      le_bot_iff.mp (by simpa only [hN n hn] using G.negativeChain_le n j)
    simp only [funext hz, iSup_bot, hN n hn]
    exact ⟨fun _ => disjoint_bot_left, trivial⟩
  · intro n ih
    obtain ⟨hind, hspan⟩ := ih (n + 2) (by omega)
    have ht : (⨆ j : ℕ, G.negativeChain n (j + 1)) = G.previousImage n := by
      simp_rw [G.negativeChain_succ]
      rw [← Submodule.map_iSup, hspan]
      unfold previousImage
      congr 2
      push_cast; omega
    have hind' : iSupIndep (fun j => G.negativeChain n (j + 1)) := by
      simp_rw [G.negativeChain_succ]
      exact independent_map_on_subspace _ (D (-((n + 2 : ℕ) : ℤ)))
        (G.negativeChain_le (n + 2)) hind L
        (fun _ hx _ hy he => G.raising_injective_negative_previous n hx hy he)
    have hhead : Disjoint (G.negativeChain n 0)
        (⨆ j : ℕ, G.negativeChain n (j + 1)) := by
      rw [G.negativeChain_zero, ht]
      exact G.primitive_previousImage_disjoint n
    refine ⟨independent_nat_head _ hind' hhead, ?_⟩
    rw [nat_iSup_head_tail, G.negativeChain_zero, ht]
    exact G.primitive_sup_previousImage n

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator

