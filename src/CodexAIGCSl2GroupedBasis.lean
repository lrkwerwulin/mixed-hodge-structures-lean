import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Real.Basic

/-! Grouping an actual finite basis gives an internal family of subspaces. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V ι κ : Type*} [AddCommGroup V] [Module ℝ V] [Finite ι] [DecidableEq κ]

def groupedBasisSpace (b : Module.Basis ι ℝ V) (g : ι → κ) (k : κ) : Submodule ℝ V :=
  ⨆ i,⨆ (_ : g i=k),Submodule.span ℝ {b i}

theorem groupedBasis_internal (b : Module.Basis ι ℝ V) (g : ι → κ) :
    DirectSum.IsInternal (groupedBasisSpace b g) := by
  have hi := b.linearIndependent.iSupIndep_span_singleton
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro k
    have hd : Disjoint
        (⨆ i∈{i | g i=k},Submodule.span ℝ {b i})
        (⨆ i∈{i | g i≠k},Submodule.span ℝ {b i}) :=
      hi.disjoint_biSup_biSup' (Set.disjoint_left.mpr (by intro i hk hn; exact hn hk))
        (Set.toFinite _)
    apply hd.mono_right
    apply iSup_le
    intro l
    apply iSup_le
    intro hl
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    exact le_iSup_of_le i (le_iSup_of_le (by change g i≠k; rw [hi]; exact hl) le_rfl)
  · apply le_antisymm le_top
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hsub : Submodule.span ℝ {b i}≤⨆ k,groupedBasisSpace b g k := by
      apply le_iSup_of_le (g i)
      exact le_iSup_of_le i (le_iSup_of_le rfl le_rfl)
    exact hsub (Submodule.mem_span_singleton_self (b i))

end CodexAIGC.MixedHodge.Sl2Lefschetz
