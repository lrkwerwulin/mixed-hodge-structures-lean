import CodexAIGCSl2Diagonalization
import CodexAIGCSl2WeightEmbedding

/-! Every finite-dimensional real matrix-sl2 module is the internal sum of its
actual integer B-weight spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

def bookIntegerWeightSpace (z : ℤ) : Submodule ℝ V :=
  (LieModule.toEnd ℝ RealSl2 V b).eigenspace (z:ℝ)

omit [FiniteDimensional ℝ V] in
theorem book_submodule_le_integer_weights (A : LieSubmodule ℝ RealSl2 V) (m N : ℕ)
    (hN : (⨆ j ∈ Finset.range N,(LieModule.toEnd ℝ RealSl2 A b).eigenspace
      (-(m:ℝ)+2*(j:ℝ)))=⊤) :
    A.toSubmodule ≤ ⨆ z : ℤ,bookIntegerWeightSpace (V := V) z := by
  exact submodule_le_integer_eigenspaces A.toSubmodule
    (LieModule.toEnd ℝ RealSl2 V b) (LieModule.toEnd ℝ RealSl2 A b)
    (fun _ => rfl) m N hN

theorem book_casimirBlock_le_integer_weights (m : ℕ) (n : ℕ∞) :
    (bookCasimirBlock (V := V) (casimirEigenvalue m) n).toSubmodule ≤
      ⨆ z : ℤ,bookIntegerWeightSpace (V := V) z := by
  obtain ⟨N,hN⟩ := book_casimir_block_cartan_diagonalizable (V := V) m n
  exact book_submodule_le_integer_weights _ m N hN

theorem book_integer_weight_spaces_span :
    (⨆ z : ℤ,bookIntegerWeightSpace (V := V) z)=⊤ := by
  apply le_antisymm le_top
  obtain ⟨m,n,hn⟩ := book_casimir_blocks_span (V := V)
  rw [← hn]
  apply iSup_le
  intro j
  apply iSup_le
  intro _
  exact book_casimirBlock_le_integer_weights j n

theorem book_integer_weight_decomposition :
    DirectSum.IsInternal (bookIntegerWeightSpace (V := V)) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact (LieModule.toEnd ℝ RealSl2 V b).eigenspaces_iSupIndep.comp
      (Int.cast_injective (α := ℝ))
  · exact book_integer_weight_spaces_span

end CodexAIGC.MixedHodge.Sl2Lefschetz

