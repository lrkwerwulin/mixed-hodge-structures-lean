import CodexAIGCSl2BookCasimirPrimitive
import CodexAIGCSl2UniquePrimitiveWeight
import CodexAIGCSl2ScalarPrimitiveSpectrum

/-! Actual Cartan diagonalization is derived block by block, never assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem eigenspace_neg_end (H : Module.End ℝ V) (μ : ℝ) :
    (-H).eigenspace (-μ)=H.eigenspace μ := by
  ext v
  simp only [Module.End.mem_eigenspace_iff,LinearMap.neg_apply,neg_smul,neg_inj]

variable [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_casimir_block_cartan_diagonalizable (m : ℕ) (n : ℕ∞) :
    ∃ N : ℕ,(⨆ j ∈ Finset.range N,
      (LieModule.toEnd ℝ RealSl2 (bookCasimirBlock (V := V) (casimirEigenvalue m) n) b).eigenspace
        (-(m:ℝ)+2*(j:ℝ)))=⊤ := by
  let A := bookCasimirBlock (V := V) (casimirEigenvalue m) n
  let ρ := LieModule.toEnd ℝ RealSl2 A
  have hpker : bookPrimitiveCartan (V := A)=(m:ℝ) • 1 :=
    book_primitiveCartan_eq_smul_of_unique_primitive_weight (m:ℝ)
      (fun {_ _} P => book_casimir_block_primitive_weight m n P)
  have hp : ∀ v : A,ρ lambda v=0 → ρ (-b) v=(m:ℝ) • v := by
    intro v hv
    have hh := LinearMap.congr_fun hpker (⟨v,hv⟩ : primitiveSpace (V := A) lambda)
    exact congrArg Subtype.val hh
  obtain ⟨N,hN⟩ := book_lowering_isNilpotent (V := A)
  have hdiag := scalar_primitive_eigenspace_decomposition (ρ (-b)) (ρ lambda)
    book_cartan_lowering_relation (m:ℝ) hp N hN
  refine ⟨N,?_⟩
  have hB : ρ b=-ρ (-b) := by simp only [map_neg,neg_neg]
  have heq : ∀ j : ℕ,(ρ b).eigenspace (-(m:ℝ)+2*(j:ℝ))=
      (ρ (-b)).eigenspace ((m:ℝ)-2*(j:ℝ)) := by
    intro j
    have hw : -(m:ℝ)+2*(j:ℝ)=-((m:ℝ)-2*(j:ℝ)) := by ring
    rw [hB,hw,eigenspace_neg_end]
  change (⨆ j ∈ Finset.range N,(ρ b).eigenspace (-(m:ℝ)+2*(j:ℝ)))=⊤
  simp_rw [heq]
  exact hdiag

end CodexAIGC.MixedHodge.Sl2Lefschetz
