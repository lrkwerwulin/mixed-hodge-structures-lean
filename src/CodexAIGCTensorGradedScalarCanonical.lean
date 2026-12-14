import CodexAIGCTensorGradedScalarSum
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
open scoped TensorProduct DirectSum
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance canonicalScalarC_Q_GE : C.toWeighted.complex.IsStrictlyGE N := inferInstanceAs (C.complex.IsStrictlyGE N)
local instance canonicalScalarD_Q_GE : D.toWeighted.complex.IsStrictlyGE M := inferInstanceAs (D.complex.IsStrictlyGE M)
local instance canonicalScalarC_C_GE : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
local instance canonicalScalarD_C_C_GE : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M
local instance canonicalScalarC_graded_GE (a : ℤ) : (C.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE N := C.weightGraded_isStrictlyGE a N inferInstance
local instance canonicalScalarD_graded_GE (a : ℤ) : (D.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE M := D.weightGraded_isStrictlyGE a M inferInstance

theorem tensorGradedScalar_canonical_commutes (m : ℤ) :
    (C.tensorGradedScalarCanonicalIso D N M m).hom ≫
      (C.tensorRationalNativeWeightGradedIso D N M m).hom =
    (C.tensorGradedScalarSumIso D N M m).hom ≫
      (C.toComplexBifiltered.toWeightedCochainComplex.tensorIndexedGradedComplexIso
        D.toComplexBifiltered.toWeightedCochainComplex N M m).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul z v =>
    induction v using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
    | of a v =>
      change (((C.tensorRationalNativeWeightGradedIso D N M m).hom.f n).hom)
        (z ⊗ₜ[ℚ] (((C.toWeighted.tensorIndexedGradedComplexIso D.toWeighted N M m).hom.f n).hom)
          (DirectSum.lof ℚ ℤ
            (fun a => (CochainTensor.complex (C.toWeighted.weightGraded a)
              (D.toWeighted.weightGraded (m-a))).X n) a v)) =
        (((C.toComplexBifiltered.toWeightedCochainComplex.tensorIndexedGradedComplexIso
          D.toComplexBifiltered.toWeightedCochainComplex N M m).hom.f n).hom)
          ((((C.tensorGradedScalarSumIso D N M m).hom.f n).hom)
            (z ⊗ₜ[ℚ] DirectSum.lof ℚ ℤ
              (fun a => (CochainTensor.complex (C.toWeighted.weightGraded a)
                (D.toWeighted.weightGraded (m-a))).X n) a v))
      erw [C.toWeighted.tensorIndexedGradedComplexIso_lof D.toWeighted N M m n a v]
      rw [C.tensorGradedScalarSumIso_lof D N M m n a z v]
      erw [WeightedCochainComplex.tensorIndexedGradedComplexIso_lof]
      let E := (Hom.isoApp (C.gradedPairScalarComplexIso D N M a (m-a)) n).toLinearEquiv
      have h := congrArg (fun f => f (E.symm (z ⊗ₜ[ℚ] v)))
        (C.tensorGradedScalar_term_naturality D N M a (m-a) m n (by omega))
      change (((C.tensorRationalNativeWeightGradedIso D N M m).hom.f n).hom)
          (((C.toWeighted.gradedTensorMapTerm D.toWeighted N M a (m-a) m n (by omega)).baseChange ℂ)
            (E (E.symm (z ⊗ₜ[ℚ] v)))) =
        (C.toComplexBifiltered.toWeightedCochainComplex.gradedTensorMapTerm
          D.toComplexBifiltered.toWeightedCochainComplex N M a (m-a) m n (by omega))
            (E.symm (z ⊗ₜ[ℚ] v)) at h
      rw [E.apply_symm_apply] at h
      exact h

theorem tensorGradedScalarComparisonIso_eq (m : ℤ) :
    C.tensorGradedScalarComparisonIso D N M m = C.tensorGradedScalarCanonicalIso D N M m := by
  apply Iso.ext
  apply (cancel_mono (C.tensorRationalNativeWeightGradedIso D N M m).hom).mp
  change (C.tensorGradedScalarSumIso D N M m).hom ≫
      (C.toComplexBifiltered.toWeightedCochainComplex.tensorIndexedGradedComplexIso
        D.toComplexBifiltered.toWeightedCochainComplex N M m).hom ≫
      (C.tensorRationalNativeWeightGradedIso D N M m).inv ≫
      (C.tensorRationalNativeWeightGradedIso D N M m).hom = _
  simp only [Iso.inv_hom_id, Category.comp_id]
  exact (C.tensorGradedScalar_canonical_commutes D N M m).symm
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex