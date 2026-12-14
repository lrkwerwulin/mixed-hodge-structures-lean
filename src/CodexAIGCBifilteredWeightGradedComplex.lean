import CodexAIGCBifilteredComplex
import CodexAIGCBifilteredWeightSplitting
import Mathlib.Algebra.Homology.Embedding.CochainComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)
def weightGradedFiltered (m : ℤ) : BifilteredCochainComplex.{u} K where
  complex := C.toWeightedCochainComplex.weightGraded m
  weight _ := IncreasingFiltration.concentrated 0
  weight_preserves := by
    intro i j a
    by_cases ha : a<0 <;> simp [IncreasingFiltration.concentrated,ha]
  filtration i := BifilteredWeightSplitting.gradedHodge (C.weight i) (C.filtration i) m
  filtration_preserves := by
    intro i j p
    rintro z ⟨x,⟨t,ht,rfl⟩,rfl⟩
    refine ⟨⟨(C.complex.d i j).hom t.val,C.weight_preserves i j m ⟨t.val,t.property,rfl⟩⟩,
      C.filtration_preserves i j p ⟨t.val,ht,rfl⟩,rfl⟩
theorem weightGradedFiltered_isStrictlyGE (m N : ℤ) (hC : C.complex.IsStrictlyGE N) :
    (C.weightGradedFiltered m).complex.IsStrictlyGE N := by
  letI := hC
  apply (C.weightGradedFiltered m).complex.isStrictlyGE_iff N |>.mpr
  intro i hi
  letI : Subsingleton (C.complex.X i) :=
    ModuleCat.subsingleton_of_isZero (C.complex.isZero_of_isStrictlyGE N i hi)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => ?_⟩
  obtain ⟨v,rfl⟩ := ((C.weight i).gradedDenominator m).mkQ_surjective x
  obtain ⟨w,rfl⟩ := ((C.weight i).gradedDenominator m).mkQ_surjective y
  have he : v=w := Subsingleton.elim _ _
  rw [he]
end CodexAIGC.MixedHodge.BifilteredCochainComplex
