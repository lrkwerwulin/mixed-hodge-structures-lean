import CodexAIGCSl2PrimitiveKernelWeights

/-! Actual ambient primitive-weight subspaces span the primitive kernel;
their raised images give the corresponding raising layer. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_primitive_weight_spaces_span :
    (⨆ m,bookPrimitiveWeightSpace (V := V) m)=primitiveSpace (V := V) lambda := by
  simp_rw [← book_primitive_kernel_weight_map_eq]
  rw [← Submodule.map_iSup,
    (book_primitive_kernel_weights_internal (V := V)).submodule_iSup_eq_top,
    Submodule.map_top,Submodule.range_subtype]

theorem book_primitiveLayer_eq_iSup (r : ℕ) :
    bookPrimitiveLayer (V := V) r =
      ⨆ m,(bookPrimitiveWeightSpace (V := V) m).map ((raising ell)^r) := by
  change (primitiveSpace (V := V) lambda).map ((raising ell)^r) = _
  rw [← book_primitive_weight_spaces_span,Submodule.map_iSup]

end CodexAIGC.MixedHodge.Sl2Lefschetz
