import CodexAIGCKahlerPrimitiveDecomposition

/-! The first displayed decomposition in book 1.28(2) uses the constant
primitive degree 2n-k. At k=0 and n>0 its right side is actually zero,
whereas the true degree-zero covectors are nonzero. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

theorem frame_degree_zero_ne_bot (b : PairedFrame n M) :
    (⋀[ℝ]^0 M) ≠ ⊥ := by
  intro hz
  let s : Set.powersetCard (Fin n × Fin 2) 0 := ⟨∅, by simp⟩
  have hne := (b.exteriorPower 0).ne_zero s
  apply hne
  apply Subtype.ext
  have hm : (b.exteriorPower 0 s : ExteriorAlgebra ℝ M) ∈ (⊥ : Submodule ℝ (ExteriorAlgebra ℝ M)) :=
    hz ▸ (b.exteriorPower 0 s).property
  simp at hm

theorem frame_printed_primitive_degree_span_zero (b : PairedFrame n M) (hn : 0 < n) :
    (⨆ r : ℕ, (framePrimitiveDegree b ((2 * n : ℕ) : ℤ)).map
      ((frameLefschetzRaising b)^r)) = ⊥ := by
  rw [framePrimitiveDegree_high_eq_bot b (2 * n) (by omega)]
  simp

theorem frame_printed_decomposition_false (b : PairedFrame n M) (hn : 0 < n) :
    (⋀[ℝ]^0 M) ≠ (⨆ r : ℕ, (framePrimitiveDegree b ((2 * n : ℕ) : ℤ)).map
      ((frameLefschetzRaising b)^r)) := by
  rw [frame_printed_primitive_degree_span_zero b hn]
  exact frame_degree_zero_ne_bot b

end CodexAIGC.MixedHodge.KahlerCovectorOperators