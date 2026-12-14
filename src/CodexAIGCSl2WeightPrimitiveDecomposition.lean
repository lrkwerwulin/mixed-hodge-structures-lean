import CodexAIGCSl2CollectedWeightDecomposition

/-! The actual primitive decomposition of each real weight space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

def bookWeightPrimitiveLayer (μ : ℝ) (r : ℕ) : Submodule ℝ V :=
  (primitiveSpace (V := V) lambda ⊓
    (LieModule.toEnd ℝ RealSl2 V b).eigenspace (μ-2*(r:ℝ))).map ((raising ell)^r)

omit [FiniteDimensional ℝ V] in
theorem book_weightPrimitiveLayer_le_weight (μ : ℝ) (r : ℕ) :
    bookWeightPrimitiveLayer (V := V) μ r ≤
      (LieModule.toEnd ℝ RealSl2 V b).eigenspace μ := by
  rintro _ ⟨v,hv,rfl⟩
  by_cases hz : v=0
  · simp only [hz,map_zero]
    exact Submodule.zero_mem _
  · let P := bookPrimitiveVector hz hv.1 (Module.End.mem_eigenspace_iff.mp hv.2)
    have h := P.raising_weight bookBasis_triple r
    rw [grading_neg_b_apply] at h
    have hc : μ-2*(r:ℝ)+2*(r:ℝ)=μ := by ring
    rw [hc] at h
    apply Module.End.mem_eigenspace_iff.mpr
    exact h

theorem book_weight_primitive_decomposition_span (μ : ℝ) :
    (⨆ r,bookWeightPrimitiveLayer (V := V) μ r)=
      (LieModule.toEnd ℝ RealSl2 V b).eigenspace μ := by
  apply le_antisymm
  · exact iSup_le (book_weightPrimitiveLayer_le_weight μ)
  · rw [book_weight_eq_collected_basis_span]
    apply iSup_le
    rintro ⟨m,⟨j,k⟩⟩
    apply iSup_le
    intro hμ
    apply Submodule.span_le.mpr
    rintro v (rfl : v=collectedPrimitiveBasis (V := V) ⟨m,⟨j,k⟩⟩)
    rw [collectedPrimitiveBasis_apply]
    apply (le_iSup (bookWeightPrimitiveLayer (V := V) μ) j.val)
    refine ⟨(primitiveMultiplicityBasis (V := V) m k : V),⟨
      (primitiveMultiplicityBasis (V := V) m k).property.1,?_⟩,rfl⟩
    have h := (primitiveMultiplicityBasis (V := V) m k).property.2
    change -(m:ℝ)+2*(j.val:ℝ)=μ at hμ
    have he : μ-2*(j.val:ℝ)=-(m:ℝ) := by linarith
    rw [he]
    exact h

theorem book_weight_primitive_layers_independent (μ : ℝ) :
    iSupIndep (bookWeightPrimitiveLayer (V := V) μ) := by
  apply (book_primitive_raising_decomposition (V := V)).submodule_iSupIndep.mono
  intro r
  exact Submodule.map_mono inf_le_left

theorem book_weightPrimitiveLayer_eq_bot (μ : ℝ) (r : ℕ) (hr : (r:ℝ)<μ) :
    bookWeightPrimitiveLayer (V := V) μ r=⊥ := by
  apply le_antisymm ?_ bot_le
  rintro _ ⟨v,hv,rfl⟩
  change ((raising ell)^r) v=0
  by_cases hz : v=0
  · rw [hz,map_zero]
  · let P := bookPrimitiveVector hz hv.1 (Module.End.mem_eigenspace_iff.mp hv.2)
    obtain ⟨m,hm⟩ := P.weight_eq_neg_nat bookBasis_triple
    have hmr : (m:ℝ)<(r:ℝ) := by linarith
    exact P.raising_above_top_zero bookBasis_triple hm (by exact_mod_cast hmr)

theorem book_weight_primitive_decomposition_span_restricted (μ : ℝ) :
    (⨆ r : {r : ℕ | μ≤(r:ℝ)},bookWeightPrimitiveLayer (V := V) μ r.val)=
      (LieModule.toEnd ℝ RealSl2 V b).eigenspace μ := by
  apply le_antisymm
  · exact iSup_le (fun r => book_weightPrimitiveLayer_le_weight μ r.val)
  · rw [← book_weight_primitive_decomposition_span]
    apply iSup_le
    intro r
    by_cases hr : μ≤(r:ℝ)
    · exact le_iSup (fun r : {r : ℕ | μ≤(r:ℝ)} =>
        bookWeightPrimitiveLayer (V := V) μ r.val) ⟨r,hr⟩
    · rw [book_weightPrimitiveLayer_eq_bot μ r (lt_of_not_ge hr)]
      exact bot_le

theorem book_weight_primitive_layers_restricted_independent (μ : ℝ) :
    iSupIndep (fun r : {r : ℕ | μ≤(r:ℝ)} =>
      bookWeightPrimitiveLayer (V := V) μ r.val) :=
  (book_weight_primitive_layers_independent μ).comp Subtype.val_injective

theorem book_weight_primitive_decomposition (μ : ℝ) :
    DirectSum.IsInternal (fun r : {r : ℕ | μ≤(r:ℝ)} =>
      (bookWeightPrimitiveLayer (V := V) μ r.val).comap
        ((LieModule.toEnd ℝ RealSl2 V b).eigenspace μ).subtype) := by
  have h := DirectSum.isInternal_biSup_submodule_of_iSupIndep
    (A := bookWeightPrimitiveLayer (V := V) μ) {r : ℕ | μ≤(r:ℝ)}
    (book_weight_primitive_layers_restricted_independent (V := V) μ)
  have hs : (⨆ r∈{r : ℕ | μ≤(r:ℝ)},bookWeightPrimitiveLayer (V := V) μ r)=
      (LieModule.toEnd ℝ RealSl2 V b).eigenspace μ := by
    rw [← iSup_subtype'']
    exact book_weight_primitive_decomposition_span_restricted μ
  rw [hs] at h
  exact h

end CodexAIGC.MixedHodge.Sl2Lefschetz
