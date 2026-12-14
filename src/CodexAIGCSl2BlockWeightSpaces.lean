import CodexAIGCSl2PrimitiveBlockDecomposition

/-! The primitive layers are exactly the weight spaces of a Casimir block. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_casimirBlock_weight_eq_primitiveLayer (m : ℕ) (n : ℕ∞)
    (j : Fin (m+1)) :
    (LieModule.toEnd ℝ RealSl2 (bookCasimirBlock (V := V) (casimirEigenvalue m) n) b).eigenspace
      (-(m:ℝ)+2*(j.val:ℝ)) =
        bookPrimitiveLayer (V := bookCasimirBlock (V := V) (casimirEigenvalue m) n) j.val := by
  let A := bookCasimirBlock (V := V) (casimirEigenvalue m) n
  have hp : bookPrimitiveCartan (V := A)=(m:ℝ) • 1 :=
    book_primitiveCartan_eq_smul_of_unique_primitive_weight (m:ℝ)
      (fun {_ _} P => book_casimir_block_primitive_weight m n P)
  let layers : Fin (m+1) → Submodule ℝ A := fun i => bookPrimitiveLayer i.val
  let weights : Fin (m+1) → Submodule ℝ A := fun i =>
    (LieModule.toEnd ℝ RealSl2 A b).eigenspace (-(m:ℝ)+2*(i.val:ℝ))
  have hi : iSupIndep weights :=
    (LieModule.toEnd ℝ RealSl2 A b).eigenspaces_iSupIndep.comp (by
      intro i k h
      apply Fin.ext
      have heq : (i.val:ℝ)=(k.val:ℝ) := by linarith
      exact_mod_cast heq)
  have hf : iSup layers=⊤ :=
    (book_casimir_block_primitive_layers_internal (V := V) m n).submodule_iSup_eq_top
  have heq : layers=weights := (hi.le_iff_eq_of_iSup_eq_top hf).mp
    (fun i => book_primitiveLayer_le_weight m i.val hp)
  exact (congrFun heq j).symm

end CodexAIGC.MixedHodge.Sl2Lefschetz
