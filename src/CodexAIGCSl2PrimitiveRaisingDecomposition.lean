import CodexAIGCSl2CompleteReducibility
import CodexAIGCSl2PrimitiveRaisingSpan

/-! The book's decomposition grouped by the actual raising degree. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem submodule_map_eq_iSup_basis {ι : Type*} (P : Submodule ℝ V)
    (b : Module.Basis ι ℝ P) (f : Module.End ℝ V) :
    P.map f=⨆ i,Submodule.span ℝ {f (b i : V)} := by
  calc
    P.map f=(⊤ : Submodule ℝ P).map (f.comp P.subtype) := by
      rw [Submodule.map_top,LinearMap.range_comp,Submodule.range_subtype]
    _ = _ := by
      rw [← b.span_eq,Submodule.map_span,← Set.range_comp,Submodule.span_range_eq_iSup]
      rfl

variable [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

def primitiveRaisingDegree :
    (Σ m : ℕ,Σ _j : Fin (m+1),Fin (primitiveMultiplicityDimension (V := V) m)) → ℕ :=
  fun i => i.2.1.val

theorem book_primitiveLayer_eq_grouped_basis (r : ℕ) :
    bookPrimitiveLayer (V := V) r =
      groupedBasisSpace (collectedPrimitiveBasis (V := V)) (primitiveRaisingDegree (V := V)) r := by
  apply le_antisymm
  · rw [book_primitiveLayer_eq_iSup]
    apply iSup_le
    intro m
    rw [submodule_map_eq_iSup_basis _ (primitiveMultiplicityBasis (V := V) m)]
    apply iSup_le
    intro k
    apply Submodule.span_le.mpr
    rintro v (rfl : v=((raising ell)^r) (primitiveMultiplicityBasis (V := V) m k : V))
    by_cases hr : r≤m
    · let j : Fin (m+1) := ⟨r,by omega⟩
      have hs : Submodule.span ℝ {collectedPrimitiveBasis (V := V) ⟨m,⟨j,k⟩⟩}≤
          groupedBasisSpace (collectedPrimitiveBasis (V := V)) (primitiveRaisingDegree (V := V)) r :=
        le_iSup_of_le ⟨m,⟨j,k⟩⟩ (le_iSup_of_le rfl le_rfl)
      rw [← collectedPrimitiveBasis_apply m j k]
      exact hs (Submodule.mem_span_singleton_self _)
    · rw [book_primitive_weight_raising_above m r (by omega)]
      exact Submodule.zero_mem _
  · apply iSup_le
    rintro ⟨m,⟨j,k⟩⟩
    apply iSup_le
    intro hj
    apply Submodule.span_le.mpr
    rintro v (rfl : v=collectedPrimitiveBasis (V := V) ⟨m,⟨j,k⟩⟩)
    rw [collectedPrimitiveBasis_apply]
    change j.val=r at hj
    rw [hj]
    exact ⟨(primitiveMultiplicityBasis (V := V) m k : V),
      (primitiveMultiplicityBasis (V := V) m k).property.1,rfl⟩

theorem book_primitive_raising_decomposition :
    DirectSum.IsInternal (bookPrimitiveLayer (V := V)) := by
  letI := Module.Finite.finite_basis (collectedPrimitiveBasis (V := V))
  have h : bookPrimitiveLayer (V := V)=
      groupedBasisSpace (collectedPrimitiveBasis (V := V)) (primitiveRaisingDegree (V := V)) :=
    funext book_primitiveLayer_eq_grouped_basis
  rw [h]
  exact groupedBasis_internal _ _

end CodexAIGC.MixedHodge.Sl2Lefschetz
