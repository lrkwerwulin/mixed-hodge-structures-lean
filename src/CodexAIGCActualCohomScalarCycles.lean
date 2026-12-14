import CodexAIGCBifilteredComplex
import CodexAIGCSpectralConvergence
import CodexAIGCFilteredCohomologySplitting
import CodexAIGCPureSubquotients
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory Complexification
variable (C : FilteredRationalCochainComplex.{u})
def cyclesComplexEquiv (n : ℤ) : Carrier (C.cochainCycles n) ≃ₗ[ℂ]
    C.toComplexBifiltered.toWeightedCochainComplex.cochainCycles n :=
  (LinearEquiv.ofInjective ((C.cochainCycles n).subtype.baseChange ℂ)
    (tensorSubspaceEmbedding_injective _)).trans
      (LinearEquiv.ofEq _ _ (rational_kernel_embedding_range (C.complex.d n (n+1)).hom))
@[simp] theorem cyclesComplexEquiv_coe (n : ℤ) (x : Carrier (C.cochainCycles n)) :
    (C.cyclesComplexEquiv n x).val = (C.cochainCycles n).subtype.baseChange ℂ x := rfl

theorem cyclesComplexEquiv_subspace (n : ℤ) (P : Submodule ℂ (Carrier (C.complex.X n))) :
    ((P.comap (C.toComplexBifiltered.toWeightedCochainComplex.cochainCycles n).subtype).map
      (C.cyclesComplexEquiv n).symm.toLinearMap) =
      P.comap ((C.cochainCycles n).subtype.baseChange ℂ) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change (C.cochainCycles n).subtype.baseChange ℂ ((C.cyclesComplexEquiv n).symm x) ∈ P
    have he := C.cyclesComplexEquiv_coe n ((C.cyclesComplexEquiv n).symm x)
    rw [LinearEquiv.apply_symm_apply] at he
    rw [← he]
    exact hx
  · intro hy
    refine ⟨C.cyclesComplexEquiv n y,?_,?_⟩
    · change (C.cyclesComplexEquiv n y).val ∈ P
      simpa only [cyclesComplexEquiv_coe,Submodule.mem_comap] using hy
    · exact (C.cyclesComplexEquiv n).symm_apply_apply y
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex