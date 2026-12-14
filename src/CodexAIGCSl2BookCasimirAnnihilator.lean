import CodexAIGCSl2BookCasimir
import CodexAIGCSl2SpectralProducts
import CodexAIGCSl2CommutingAnnihilator

/-! The finite Casimir spectral polynomial is derived from the primitive kernel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

def casimirEigenvalue (j : ℕ) : ℝ := (j:ℝ)*((j:ℝ)+2)

def bookCasimirSpectralProduct (n : ℕ) : Module.End ℝ V :=
  spectralProduct (bookCasimir (V := V)) (Finset.range n) casimirEigenvalue

theorem book_casimir_spectralProduct_nilpotent :
    ∃ n : ℕ,IsNilpotent (bookCasimirSpectralProduct (V := V) n) := by
  obtain ⟨n,hn⟩ := book_primitive_integer_decomposition (V := V)
  let Q := bookCasimirSpectralProduct (V := V) n
  have hs : (⊤ : Submodule ℝ (primitiveSpace (V := V) lambda)) ≤
      (LinearMap.ker Q).comap (primitiveSpace (V := V) lambda).subtype := by
    rw [← hn]
    apply iSup_le
    intro j
    apply iSup_le
    intro hj v hv
    have hh := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
    change LieModule.toEnd ℝ RealSl2 V (-b) (v:V)=(j:ℝ) • (v:V) at hh
    have hc : bookCasimir (v:V)=casimirEigenvalue j • (v:V) :=
      casimir_primitive_apply _ _ _ _ _ v.property hh
    exact spectralProduct_eigenvector_zero (bookCasimir (V := V))
      (Finset.range n) casimirEigenvalue j hj (v:V) hc
  have hq : ∀ v : V,LieModule.toEnd ℝ RealSl2 V lambda v=0 → Q v=0 := by
    intro v hv
    exact hs (show (⟨v,hv⟩ : primitiveSpace (V := V) lambda)∈⊤ from trivial)
  refine ⟨n,commuting_kernel_annihilator_nilpotent
    (LieModule.toEnd ℝ RealSl2 V lambda) Q ?_ hq book_lowering_isNilpotent⟩
  exact commute_spectralProduct (book_casimir_commutes lambda) (Finset.range n) casimirEigenvalue

end CodexAIGC.MixedHodge.Sl2Lefschetz
