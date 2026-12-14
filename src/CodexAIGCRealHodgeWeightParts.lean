import CodexAIGCRealHodgeStructure
import CodexAIGCRealDescentDecomposition

/-! The weight parts in Definition 2.1 are actual real subspaces, obtained
by descent from the complex sums of Hodge components of each weight. -/
noncomputable section
open scoped DirectSum
namespace CodexAIGC.MixedHodge.RealHodgeStructure
open RealComplexification
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def complexWeight (H : RealHodgeStructure V) (k : ℤ) : Submodule ℂ (Carrier V) :=
  ⨆ i : ℤ × ℤ,⨆ (_ : i.1+i.2=k),H.component i

theorem complexWeight_conjugate (H : RealHodgeStructure V) (k : ℤ) :
    conjSubmodule (H.complexWeight k)=H.complexWeight k := by
  have hle : conjSubmodule (H.complexWeight k) ≤ H.complexWeight k := by
    rw [complexWeight,conjSubmodule_iSup]
    refine iSup_le fun i => ?_
    rw [conjSubmodule_iSup]
    refine iSup_le fun hi => ?_
    rw [H.conjugate i.1 i.2]
    exact le_iSup_of_le (i.2,i.1) (le_iSup_of_le (by omega) le_rfl)
  apply le_antisymm hle
  have h := Submodule.map_mono hle (f := conj.toLinearMap)
  change conjSubmodule (conjSubmodule (H.complexWeight k)) ≤ conjSubmodule (H.complexWeight k) at h
  simpa using h

theorem complexWeight_isInternal (H : RealHodgeStructure V) : DirectSum.IsInternal H.complexWeight := by
  apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
  constructor
  · rw [iSupIndep_def]
    intro k
    have hd := H.components_independent.disjoint_biSup_biSup
      (s := {i : ℤ × ℤ | i.1+i.2=k}) (t := {i : ℤ × ℤ | i.1+i.2≠k})
      (Set.disjoint_left.mpr (by intro i hi hni; exact hni hi))
    apply hd.mono_right
    refine iSup_le fun j => iSup_le fun hj => ?_
    refine iSup_le fun i => iSup_le fun hi => ?_
    exact le_iSup_of_le i (le_iSup_of_le (by intro h; exact hj (hi.symm.trans h)) le_rfl)
  · apply top_unique
    rw [← H.internal.submodule_iSup_eq_top]
    refine iSup_le fun i => ?_
    exact le_iSup_of_le (i.1+i.2) (le_iSup_of_le i (le_iSup_of_le rfl le_rfl))

def weightPart (H : RealHodgeStructure V) (k : ℤ) : Submodule ℝ V := realDescent (H.complexWeight k)

theorem weightPart_complexification (H : RealHodgeStructure V) (k : ℤ) :
    (H.weightPart k).baseChange ℂ=H.complexWeight k :=
  realDescent_baseChange (H.complexWeight k) (H.complexWeight_conjugate k)

def weightPartComplexEquiv (H : RealHodgeStructure V) (k : ℤ) :
    Carrier (H.weightPart k) ≃ₗ[ℂ] H.complexWeight k :=
  realDescentComplexification (H.complexWeight k) (H.complexWeight_conjugate k)

theorem weightParts_isInternal (H : RealHodgeStructure V) : DirectSum.IsInternal H.weightPart :=
  realDescent_isInternal H.complexWeight H.complexWeight_isInternal H.complexWeight_conjugate

def weightDecompositionEquiv (H : RealHodgeStructure V) :
    (⨁ k : ℤ,H.weightPart k) ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _) H.weightParts_isInternal

end CodexAIGC.MixedHodge.RealHodgeStructure
