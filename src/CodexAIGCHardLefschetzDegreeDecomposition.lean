import CodexAIGCHardLefschetzPositiveDecomposition
import CodexAIGCIndependentRefinement

/-! The complete actual space is the internal sum of the primitive chain
pieces in its integer degrees, derived solely from hard Lefschetz data. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator
open scoped DirectSum
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {D : ℤ → Submodule ℝ V} {L : Module.End ℝ V}

theorem degreeChain_le (G : HardLefschetzOperator D L) (k : ℤ) (j : ℕ) :
    G.degreeChain k j ≤ D k := by
  rw [← (G.degreeChains_independent_and_span k).2]
  exact le_iSup _ j

theorem degreeChains_internal (G : HardLefschetzOperator D L) :
    DirectSum.IsInternal (fun i : ℤ × ℕ => G.degreeChain i.1 i.2) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · have h := independent_refinement D G.internal.submodule_iSupIndep
      G.degreeChain (fun k => (G.degreeChains_independent_and_span k).1)
      G.degreeChain_le
    exact h.comp (f := fun i : ℤ × ℕ => (⟨i.1, i.2⟩ : Σ _k : ℤ, ℕ))
      (by intro i j hij; cases i; cases j; cases hij; rfl)
  · rw [iSup_prod]
    simp_rw [(G.degreeChains_independent_and_span _).2]
    exact G.internal.submodule_iSup_eq_top

def degreeDecompositionEquiv (G : HardLefschetzOperator D L) :
    (⨁ i : ℤ × ℕ, G.degreeChain i.1 i.2) ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _) G.degreeChains_internal

@[simp] theorem degreeDecompositionEquiv_lof (G : HardLefschetzOperator D L)
    (i : ℤ × ℕ) (x : G.degreeChain i.1 i.2) :
    G.degreeDecompositionEquiv (DirectSum.lof ℝ (ℤ × ℕ)
      (fun i => G.degreeChain i.1 i.2) i x) = (x : V) := by
  simp only [degreeDecompositionEquiv, LinearEquiv.ofBijective_apply,
    DirectSum.coeLinearMap_lof]

end CodexAIGC.MixedHodge.Sl2Lefschetz.HardLefschetzOperator

