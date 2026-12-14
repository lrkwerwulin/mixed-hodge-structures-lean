import CodexAIGCSl2PrimitiveDecomposition
import CodexAIGCSl2PrimitiveWeightSpaces

/-! A positive uniform Casimir-block index, including the zero representation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_positive_primitive_blocks : ∃ n : ℕ,1≤n ∧
    DirectSum.IsInternal (fun m : ℕ =>
      (bookCasimirBlock (V := V) (casimirEigenvalue m) n).toSubmodule) := by
  obtain ⟨n,hn⟩ := book_casimir_blocks_internal (V := V)
  refine ⟨n+1,by omega,DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_⟩
  · change iSupIndep (fun m : ℕ =>
      (bookCasimir (V := V)).genEigenspace (casimirEigenvalue m) ((n+1 : ℕ) : ℕ∞))
    exact (bookCasimir (V := V)).independent_genEigenspace ((n+1 : ℕ) : ℕ∞) |>.comp casimirEigenvalue_injective
  · apply le_antisymm le_top
    rw [← hn.submodule_iSup_eq_top]
    apply iSup_mono
    intro m
    exact ((bookCasimir (V := V)).genEigenspace (casimirEigenvalue m)).monotone
      (by exact_mod_cast Nat.le_succ n)

end CodexAIGC.MixedHodge.Sl2Lefschetz
