import CodexAIGCSl2PrimitiveLayerDimension
import CodexAIGCSl2FiniteFamilyDimension
import CodexAIGCSl2NilpotentDimension

/-! Actual complete primitive-layer decomposition of each Casimir block. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_casimir_block_primitive_layers_internal (m : ℕ) (n : ℕ∞) :
    DirectSum.IsInternal (fun j : Fin (m+1) =>
      bookPrimitiveLayer (V := bookCasimirBlock (V := V) (casimirEigenvalue m) n) j.val) := by
  let A := bookCasimirBlock (V := V) (casimirEigenvalue m) n
  have hp : bookPrimitiveCartan (V := A)=(m:ℝ) • 1 :=
    book_primitiveCartan_eq_smul_of_unique_primitive_weight (m:ℝ)
      (fun {_ _} P => book_casimir_block_primitive_weight m n P)
  let L : Fin (m+1) → Submodule ℝ A := fun j => bookPrimitiveLayer (V := A) j.val
  have hi : iSupIndep L := book_primitiveLayers_independent m hp
  have hd : Module.finrank ℝ A≤(m+1)*Module.finrank ℝ (primitiveSpace (V := A) lambda) :=
    finrank_le_nilpotency_mul_kernel (LieModule.toEnd ℝ RealSl2 A lambda) (m+1)
      (book_casimir_block_lowering_pow_zero (V := V) m n)
  have hs : (∑ j : Fin (m+1),Module.finrank ℝ (L j))=
      (m+1)*Module.finrank ℝ (primitiveSpace (V := A) lambda) := by
    calc
      (∑ j : Fin (m+1),Module.finrank ℝ (L j))=
          ∑ _j : Fin (m+1),Module.finrank ℝ (primitiveSpace (V := A) lambda) := by
        apply Finset.sum_congr rfl
        intro j _
        exact book_primitiveLayer_finrank m j.val (by omega) hp
      _ = _ := by simp
  have hfull : (⨆ j,L j)=⊤ := iSup_eq_top_of_dimension_bound L hi (by rw [hs]; exact hd)
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi hfull

end CodexAIGC.MixedHodge.Sl2Lefschetz
