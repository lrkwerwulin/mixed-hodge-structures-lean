import CodexAIGCSl2PrimitiveBlockDecomposition

/-! An unconditional full primitive decomposition, first by invariant Casimir
blocks and then by the actual images of their primitive kernels. -/
noncomputable section
open DirectSum
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_nested_primitive_decomposition : ∃ n : ℕ,
    DirectSum.IsInternal
      (fun m : ℕ => (bookCasimirBlock (V := V) (casimirEigenvalue m) n).toSubmodule) ∧
    ∀ m : ℕ,DirectSum.IsInternal (fun j : Fin (m+1) =>
      bookPrimitiveLayer (V := bookCasimirBlock (V := V) (casimirEigenvalue m) n) j.val) := by
  obtain ⟨n,hn⟩ := book_casimir_blocks_internal (V := V)
  exact ⟨n,hn,fun m => book_casimir_block_primitive_layers_internal m n⟩

def bookPrimitiveBlockIndex : ℕ := (book_nested_primitive_decomposition (V := V)).choose

def bookPrimitiveBlock (m : ℕ) : LieSubmodule ℝ RealSl2 V :=
  bookCasimirBlock (casimirEigenvalue m) (bookPrimitiveBlockIndex (V := V))

theorem bookPrimitiveBlocks_internal :
    DirectSum.IsInternal (fun m : ℕ => (bookPrimitiveBlock (V := V) m).toSubmodule) :=
  (book_nested_primitive_decomposition (V := V)).choose_spec.1

def bookPrimitiveBlockEquiv (m : ℕ) :
    (⨁ (j : Fin (m+1)),bookPrimitiveLayer (V := bookPrimitiveBlock (V := V) m) j.val) ≃ₗ[ℝ]
      bookPrimitiveBlock (V := V) m :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
    ((book_nested_primitive_decomposition (V := V)).choose_spec.2 m)

def bookPrimitiveDecompositionEquiv :
    (⨁ (m : ℕ),⨁ (j : Fin (m+1)),bookPrimitiveLayer (V := bookPrimitiveBlock (V := V) m) j.val) ≃ₗ[ℝ] V :=
  (DirectSum.congrLinearEquiv (fun m => bookPrimitiveBlockEquiv (V := V) m)).trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
      (bookPrimitiveBlocks_internal (V := V)))

end CodexAIGC.MixedHodge.Sl2Lefschetz
