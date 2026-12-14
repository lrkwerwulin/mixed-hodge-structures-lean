import CodexAIGCHardLefschetzNegativeDecomposition

/-! Positive-degree primitive decomposition is transported by the actual
hard Lefschetz power map from the derived negative-degree decomposition. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

def positiveChain (G : HardLefschetzOperator D L) (n j : ℕ) : Submodule ℝ V :=
  (G.negativeChain n j).map (L ^ n)

theorem opposite_power_image (G : HardLefschetzOperator D L) (n : ℕ) :
    (D (-(n : ℤ))).map (L ^ n) = D (n : ℤ) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h := G.power_mem n hx
    have hi : -(n : ℤ) + 2 * (n : ℤ) = n := by omega
    simpa only [hi] using h
  · intro x hx
    exact ⟨(G.powerEquiv n).symm ⟨x, hx⟩,
      ((G.powerEquiv n).symm ⟨x, hx⟩).property,
      G.power_inverse_apply n ⟨x, hx⟩⟩

theorem positiveChain_eq_power (G : HardLefschetzOperator D L) (n j : ℕ) :
    G.positiveChain n j = G.chainSpace (n + 2 * j) (n + j) := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, by simp [chainMap, pow_add, Module.End.mul_apply]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨G.chainMap (n + 2 * j) j y, ⟨y, rfl⟩,
      by simp [chainMap, pow_add, Module.End.mul_apply]⟩

variable [FiniteDimensional ℝ V]

theorem positiveChains_independent_and_span (G : HardLefschetzOperator D L)
    (n : ℕ) : iSupIndep (G.positiveChain n) ∧
      (⨆ j : ℕ, G.positiveChain n j) = D (n : ℤ) := by
  obtain ⟨hind, hspan⟩ := G.negativeChains_independent_and_span n
  constructor
  · exact independent_map_on_subspace _ (D (-(n : ℤ)))
      (G.negativeChain_le n) hind (L ^ n)
      (fun _ hx _ hy he => G.power_injective_on n hx hy he)
  · simp only [positiveChain, ← Submodule.map_iSup, hspan, G.opposite_power_image]

def degreeChain (G : HardLefschetzOperator D L) (k : ℤ) (j : ℕ) : Submodule ℝ V :=
  match k with
  | .ofNat n => G.positiveChain n j
  | .negSucc n => G.negativeChain (n + 1) j

theorem degreeChains_independent_and_span (G : HardLefschetzOperator D L)
    (k : ℤ) : iSupIndep (G.degreeChain k) ∧
      (⨆ j : ℕ, G.degreeChain k j) = D k := by
  cases k with
  | ofNat n => exact G.positiveChains_independent_and_span n
  | negSucc n =>
      change iSupIndep (G.negativeChain (n + 1)) ∧
        (⨆ j : ℕ, G.negativeChain (n + 1) j) = D (Int.negSucc n)
      have hi : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      rw [hi]
      exact G.negativeChains_independent_and_span (n + 1)

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator

