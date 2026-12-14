import CodexAIGCSl2PrimitiveLayerDimension

/-! Primitive integer-weight spaces in the actual ambient representation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V]

def bookPrimitiveWeightSpace (m : ℕ) : Submodule ℝ V :=
  primitiveSpace lambda ⊓ (LieModule.toEnd ℝ RealSl2 V b).eigenspace (-(m:ℝ))

theorem book_primitiveWeightSpace_le_casimir_eigenspace (m : ℕ) :
    bookPrimitiveWeightSpace (V := V) m ≤
      (bookCasimir (V := V)).eigenspace (casimirEigenvalue m) := by
  intro v hv
  have hb := Module.End.mem_eigenspace_iff.mp hv.2
  have hh : LieModule.toEnd ℝ RealSl2 V (-b) v=(m:ℝ) • v := by
    rw [map_neg,LinearMap.neg_apply,hb]
    simp only [neg_smul,neg_neg]
  exact Module.End.mem_eigenspace_iff.mpr
    (casimir_primitive_apply _ _ _ _ _ hv.1 hh)

theorem book_primitiveWeightSpace_le_casimirBlock (m n : ℕ) (hn : 1≤n) :
    bookPrimitiveWeightSpace (V := V) m ≤
      (bookCasimirBlock (V := V) (casimirEigenvalue m) n).toSubmodule :=
  le_trans (book_primitiveWeightSpace_le_casimir_eigenspace m)
    (((bookCasimir (V := V)).genEigenspace (casimirEigenvalue m)).monotone (by exact_mod_cast hn))

variable [FiniteDimensional ℝ V]

theorem book_casimirBlock_primitive_map_eq (m n : ℕ) (hn : 1≤n) :
    (primitiveSpace (V := bookCasimirBlock (V := V) (casimirEigenvalue m) n) lambda).map
      (bookCasimirBlock (V := V) (casimirEigenvalue m) n).toSubmodule.subtype=
        bookPrimitiveWeightSpace (V := V) m := by
  let A := bookCasimirBlock (V := V) (casimirEigenvalue m) n
  have hp : bookPrimitiveCartan (V := A)=(m:ℝ) • 1 :=
    book_primitiveCartan_eq_smul_of_unique_primitive_weight (m:ℝ)
      (fun {_ _} P => book_casimir_block_primitive_weight m n P)
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hb := book_primitive_B_apply_of_scalar_cartan (m:ℝ) hp ⟨x,hx⟩
    exact ⟨congrArg Subtype.val hx,Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val hb)⟩
  · intro hv
    let x : A := ⟨v,book_primitiveWeightSpace_le_casimirBlock m n hn hv⟩
    have hx : x∈primitiveSpace (V := A) lambda := by
      apply Subtype.ext
      exact hv.1
    exact ⟨x,hx,rfl⟩

end CodexAIGC.MixedHodge.Sl2Lefschetz
