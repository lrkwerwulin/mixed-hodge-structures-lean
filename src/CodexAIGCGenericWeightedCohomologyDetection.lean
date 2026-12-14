import CodexAIGCGenericWeightedAcyclicDetection

/-! Prepared, unverified unfiltered cohomology detection from actual GrW.
This is a generic lemma on bounded degreewise weights, with no FD terms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory CategoryTheory.Limits
variable {K : Type*} [Field K] (C : WeightedCochainComplex K)

theorem cohomology_isZero_of_graded_isZero (n : ℤ)
    (hzero : ∀ a : ℤ, IsZero ((C.weightGraded a).homology n)) :
    IsZero (C.complex.homology n) := by
  have hz : ∀ x : C.complex.homology n, x=0 := by
    intro x
    obtain ⟨z,rfl⟩ := C.cohomologyProjection_surjective n x
    obtain ⟨v,hv⟩ := C.cycles_are_boundaries_of_graded_cohomology_zero n hzero z
    have he : C.cohomologyProjection n z=C.cohomologyProjection n 0 := by
      apply (C.cohomologyProjection_eq_iff n z 0).mpr
      refine ⟨v,?_⟩
      apply Subtype.ext
      change (C.complex.d (n-1) n).hom v = z.val - (0 : C.complex.X n)
      exact hv.trans (sub_zero z.val).symm
    simpa only [map_zero] using he
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩
end CodexAIGC.MixedHodge.WeightedCochainComplex
