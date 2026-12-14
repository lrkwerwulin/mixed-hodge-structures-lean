import CodexAIGCWeightGradedFiniteSupport
import CodexAIGCCochainTensorSummands
import CodexAIGCRationalHodgeComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance gradedSupportC_GE (a : ℤ) : (C.weightGraded a).IsStrictlyGE N := C.weightGraded_isStrictlyGE a N inferInstance
local instance gradedSupportD_GE (a : ℤ) : (D.weightGraded a).IsStrictlyGE M := D.weightGraded_isStrictlyGE a M inferInstance
include N M in
/-- Fixed-degree weight-pair support is finite using only degreewise W bounds and lower cochain bounds. -/
theorem tensor_weightGraded_finite_support (m n : ℤ) :
    ∃ s : Finset ℤ, ∀ a, a ∉ s →
      Subsingleton ((CochainTensor.complex (C.weightGraded a) (D.weightGraded (m-a))).X n) ∧
      Subsingleton ((CochainTensor.complex (C.weightGraded a) (D.weightGraded (m-a))).homology n) := by
  classical
  choose S hS using fun i : ℤ => (C.weight i).exists_finite_graded_support
  let s := (Finset.Icc N (n-M)).biUnion S
  refine ⟨s,?_⟩
  intro a ha
  have hi (i : ℤ) : (CochainTensor.inclusion (C.weightGraded a) (D.weightGraded (m-a)) n i).hom = 0 := by
    by_cases hit : i ∈ Finset.Icc N (n-M)
    · have hai : a ∉ S i := by
        intro hh
        exact ha (Finset.mem_biUnion.mpr ⟨i,hit,hh⟩)
      letI : Subsingleton ((C.weightGraded a).X i) := hS i a hai
      have hz := (MonoidalCategory.tensorRight ((D.weightGraded (m-a)).X (n-i))).map_isZero
        (ModuleCat.isZero_iff_subsingleton.mpr (inferInstance : Subsingleton ((C.weightGraded a).X i)))
      exact congrArg ModuleCat.Hom.hom (hz.eq_of_src
        (CochainTensor.inclusion (C.weightGraded a) (D.weightGraded (m-a)) n i) 0)
    · exact CochainTensor.inclusion_zero_outside _ _ N M n i hit
  have htop : (⊤ : Submodule ℚ ((CochainTensor.complex (C.weightGraded a) (D.weightGraded (m-a))).X n)) = ⊥ := by
    rw [← CochainTensor.summands_span (C.weightGraded a) (D.weightGraded (m-a)) n]
    simp only [hi,LinearMap.range_zero,iSup_bot]
  have ht : Subsingleton ((CochainTensor.complex (C.weightGraded a) (D.weightGraded (m-a))).X n) := by
    refine ⟨fun x y => ?_⟩
    have hx : x = 0 := by have hh : x ∈ (⊥ : Submodule ℚ _) := htop ▸ Submodule.mem_top; exact hh
    have hy : y = 0 := by have hh : y ∈ (⊥ : Submodule ℚ _) := htop ▸ Submodule.mem_top; exact hh
    exact hx.trans hy.symm
  refine ⟨ht,ModuleCat.subsingleton_of_isZero ?_⟩
  exact ShortComplex.isZero_homology_of_isZero_X₂ _ (ModuleCat.isZero_iff_subsingleton.mpr ht)
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex