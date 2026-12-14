import CodexAIGCSl2BookCasimirAnnihilator
import CodexAIGCSl2GeneralizedSpectrum
import Mathlib.Algebra.DirectSum.Internal

/-! Actual invariant generalized-Casimir blocks span every finite real sl2 module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz

theorem casimirEigenvalue_injective : Function.Injective casimirEigenvalue := by
  intro i j hij
  have hi : (0:ℝ)≤(i:ℝ) := Nat.cast_nonneg i
  have hj : (0:ℝ)≤(j:ℝ) := Nat.cast_nonneg j
  have hh : (i:ℝ)=(j:ℝ) := by
    unfold casimirEigenvalue at hij
    nlinarith
  exact_mod_cast hh

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_casimir_blocks_span : ∃ m n : ℕ,
    (⨆ j ∈ Finset.range m,(bookCasimirBlock (V := V) (casimirEigenvalue j) n).toSubmodule)=⊤ := by
  obtain ⟨m,hm⟩ := book_casimir_spectralProduct_nilpotent (V := V)
  obtain ⟨n,hn⟩ := generalized_eigenspaces_span_of_spectralProduct_nilpotent
    (bookCasimir (V := V)) (Finset.range m) casimirEigenvalue casimirEigenvalue_injective hm
  exact ⟨m,n,hn⟩

theorem book_casimir_blocks_internal : ∃ n : ℕ,
    DirectSum.IsInternal
      (fun j : ℕ => (bookCasimirBlock (V := V) (casimirEigenvalue j) n).toSubmodule) := by
  obtain ⟨m,n,hn⟩ := book_casimir_blocks_span (V := V)
  refine ⟨n,DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_⟩
  · exact (bookCasimir (V := V)).independent_genEigenspace n |>.comp casimirEigenvalue_injective
  · apply le_antisymm le_top
    rw [← hn]
    apply iSup_le
    intro j
    apply iSup_le
    intro _
    exact le_iSup (fun k : ℕ =>
      (bookCasimirBlock (V := V) (casimirEigenvalue k) n).toSubmodule) j

end CodexAIGC.MixedHodge.Sl2Lefschetz
