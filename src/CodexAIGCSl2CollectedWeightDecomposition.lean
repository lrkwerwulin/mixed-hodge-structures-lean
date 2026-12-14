import CodexAIGCSl2PrimitiveRaisingDecomposition

/-! Eigenspaces are the actual spans of the corresponding collected primitive
basis vectors. This is a derived diagonalization formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem eigenspace_eq_grouped_basis {ι : Type*} [Finite ι]
    (basis : Module.Basis ι ℝ V) (B : Module.End ℝ V) (μ : ι → ℝ)
    (h : ∀ i,B (basis i)=μ i • basis i) (ν : ℝ) :
    B.eigenspace ν=groupedBasisSpace basis μ ν := by
  classical
  have hf := (groupedBasis_internal basis μ).submodule_iSup_eq_top
  have heq : groupedBasisSpace basis μ=B.eigenspace :=
    (B.eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top hf).mp (by
      intro r
      apply iSup_le
      intro i
      apply iSup_le
      intro hi
      apply Submodule.span_le.mpr
      rintro v (rfl : v=basis i)
      exact Module.End.mem_eigenspace_iff.mpr (by rw [h i,hi]))
  exact (congrFun heq ν).symm

variable [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

def collectedPrimitiveWeight :
    (Σ m : ℕ,Σ _j : Fin (m+1),Fin (primitiveMultiplicityDimension (V := V) m)) → ℝ :=
  fun i => -(i.1:ℝ)+2*(i.2.1.val:ℝ)

theorem collectedPrimitiveBasis_cartan
    (i : Σ m : ℕ,Σ _j : Fin (m+1),Fin (primitiveMultiplicityDimension (V := V) m)) :
    ⁅b,collectedPrimitiveBasis (V := V) i⁆ =
      collectedPrimitiveWeight (V := V) i • collectedPrimitiveBasis (V := V) i := by
  rcases i with ⟨m,j,k⟩
  rw [collectedPrimitiveBasis_apply]
  have h := (primitiveBasisWitness (V := V) m k).raising_weight bookBasis_triple j.val
  rw [grading_neg_b_apply] at h
  exact h

theorem book_weight_eq_collected_basis_span (μ : ℝ) :
    (LieModule.toEnd ℝ RealSl2 V b).eigenspace μ=
      groupedBasisSpace (collectedPrimitiveBasis (V := V))
        (collectedPrimitiveWeight (V := V)) μ := by
  letI := Module.Finite.finite_basis (collectedPrimitiveBasis (V := V))
  exact eigenspace_eq_grouped_basis _ _ _ collectedPrimitiveBasis_cartan μ

end CodexAIGC.MixedHodge.Sl2Lefschetz
