import CodexAIGCSl2PrimitiveWeightSpaces

/-! The complete integer-weight decomposition of the actual primitive kernel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

def bookPrimitiveKernelWeight (m : ℕ) : Submodule ℝ (primitiveSpace (V := V) lambda) :=
  (bookPrimitiveCartan (V := V)).eigenspace (m:ℝ)

theorem book_primitive_kernel_weights_internal :
    DirectSum.IsInternal (bookPrimitiveKernelWeight (V := V)) := by
  obtain ⟨n,hn⟩ := book_primitive_integer_decomposition (V := V)
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact (bookPrimitiveCartan (V := V)).eigenspaces_iSupIndep.comp
      (Nat.cast_injective (R := ℝ))
  · apply le_antisymm le_top
    rw [← hn]
    apply iSup_le
    intro j
    apply iSup_le
    intro _
    exact le_iSup (bookPrimitiveKernelWeight (V := V)) j

omit [FiniteDimensional ℝ V] in
theorem book_primitive_kernel_weight_map_eq (m : ℕ) :
    (bookPrimitiveKernelWeight (V := V) m).map (primitiveSpace lambda).subtype=
      bookPrimitiveWeightSpace (V := V) m := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx)
    change ⁅-b,(x:V)⁆=(m:ℝ) • (x:V) at h
    rw [neg_lie] at h
    refine ⟨x.property,Module.End.mem_eigenspace_iff.mpr ?_⟩
    change ⁅b,(x:V)⁆=-(m:ℝ) • (x:V)
    simpa only [neg_neg,neg_smul] using congrArg Neg.neg h
  · intro hv
    refine ⟨⟨v,hv.1⟩,?_,rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    apply Subtype.ext
    change ⁅-b,v⁆=(m:ℝ) • v
    have hb := Module.End.mem_eigenspace_iff.mp hv.2
    change ⁅b,v⁆=-(m:ℝ) • v at hb
    rw [neg_lie,hb]
    simp only [neg_smul,neg_neg]

omit [FiniteDimensional ℝ V] in
theorem book_primitive_weight_raising_injective (m j : ℕ) (hj : j≤m) :
    Function.Injective (((raising (V := V) ell)^j).comp
      (bookPrimitiveWeightSpace (V := V) m).subtype) := by
  intro x y hxy
  apply Subtype.ext
  by_contra hne
  let z : bookPrimitiveWeightSpace (V := V) m := x-y
  have hz : (z:V)≠0 := sub_ne_zero.mpr hne
  let P := bookPrimitiveVector hz z.property.1
    (Module.End.mem_eigenspace_iff.mp z.property.2)
  apply P.raising_ne_zero bookBasis_triple rfl hj
  change ((raising ell)^j) ((x:V)-(y:V))=0
  rw [map_sub]
  exact sub_eq_zero.mpr hxy

theorem book_primitive_weight_raising_above (m j : ℕ) (hj : m<j)
    (v : bookPrimitiveWeightSpace (V := V) m) : ((raising ell)^j) (v:V)=0 := by
  by_cases hv : (v:V)=0
  · rw [hv,map_zero]
  let P := bookPrimitiveVector hv v.property.1
    (Module.End.mem_eigenspace_iff.mp v.property.2)
  exact P.raising_above_top_zero bookBasis_triple rfl hj

end CodexAIGC.MixedHodge.Sl2Lefschetz
