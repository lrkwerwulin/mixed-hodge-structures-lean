import CodexAIGCGenericEZeroStrictness

/-! Prepared, unverified actual spectral E0 dictionary and strictness.
The integer target-index simplification is explicit, so E0 column
strictness is not silently substituted for a different carrier. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type*} [Field K] (C : BifilteredCochainComplex K)

theorem pageDifferentialStrict_zero_of_graded
    (hstrict : ∀ a : ℤ,(C.weightGradedFiltered a).DifferentialStrict) :
    C.PageDifferentialStrict 0 := by
  intro a n p
  have hs := C.eZeroDifferential_strict_of_graded a (hstrict a) n p
  have hall : ∀ (b : ℤ) (hba : b=a)
      (hZ : ∀ x,x∈C.toWeightedCochainComplex.spectralCycles 0 a n →
        (C.complex.d n (n+1)).hom x∈C.toWeightedCochainComplex.spectralCycles 0 b (n+1))
      (hB : ∀ x,x∈C.toWeightedCochainComplex.spectralBoundaries 0 a n →
        (C.complex.d n (n+1)).hom x∈C.toWeightedCochainComplex.spectralBoundaries 0 b (n+1)),
      ((C.pageDirectFiltration 0 a n).step p).map
        (gradedMap (C.toWeightedCochainComplex.spectralCycles 0 a n)
          (C.toWeightedCochainComplex.spectralBoundaries 0 a n)
          (C.toWeightedCochainComplex.spectralCycles 0 b (n+1))
          (C.toWeightedCochainComplex.spectralBoundaries 0 b (n+1))
          (C.complex.d n (n+1)).hom hZ hB) =
      LinearMap.range (gradedMap (C.toWeightedCochainComplex.spectralCycles 0 a n)
          (C.toWeightedCochainComplex.spectralBoundaries 0 a n)
          (C.toWeightedCochainComplex.spectralCycles 0 b (n+1))
          (C.toWeightedCochainComplex.spectralBoundaries 0 b (n+1))
          (C.complex.d n (n+1)).hom hZ hB) ⊓
        (C.pageDirectFiltration 0 b (n+1)).step p := by
    intro b hba hZ hB
    subst b
    exact hs.trans (inf_comm _ _)
  exact hall (a-((0:ℕ):ℤ)) (by omega) _ _

end CodexAIGC.MixedHodge.BifilteredCochainComplex