import CodexAIGCNativeSheafWeightedGradedFunctor

/-! Prepared and unverified: actual native subcomplexes and weight quotients
of a bounded-below sheaf complex remain bounded below. No term finiteness is
used. This supplies genuine bounded objects for derived global sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits
variable {R : Type} [CommRing R] {X : TopCat}

theorem subcomplex_isStrictlyGE {C : Complex R X} (P : Subobject C) (n : ℤ)
    [C.IsStrictlyGE n] : (P : Complex R X).IsStrictlyGE n := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact IsZero.of_mono (P.arrow.f i) (C.isZero_of_isStrictlyGE n i)

theorem graded_isStrictlyGE (C : BoundedFiltered R X) (a n : ℤ)
    [C.complex.IsStrictlyGE n] : (C.weight.graded a).IsStrictlyGE n := by
  letI := subcomplex_isStrictlyGE (C.weight.step a) n
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  letI : Epi (C.weight.gradedProjection a) := by
    unfold Increasing.gradedProjection
    infer_instance
  exact IsZero.of_epi ((C.weight.gradedProjection a).f i)
    ((C.weight.step a : Complex R X).isZero_of_isStrictlyGE n i)

def boundedWeightStep (C : BoundedFiltered R X) (a : ℤ) :
    Comparison.BoundedCochain (NativeModuleSheaves.ModuleSheaf R X) where
  complex := C.weight.step a
  boundedBelow := by
    obtain ⟨n, hn⟩ := C.boundedBelow
    letI := hn
    exact ⟨n, subcomplex_isStrictlyGE (C.weight.step a) n⟩

def boundedWeightGrade (C : BoundedFiltered R X) (a : ℤ) :
    Comparison.BoundedCochain (NativeModuleSheaves.ModuleSheaf R X) where
  complex := C.weight.graded a
  boundedBelow := by
    obtain ⟨n, hn⟩ := C.boundedBelow
    letI := hn
    exact ⟨n, graded_isStrictlyGE C a n⟩

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData