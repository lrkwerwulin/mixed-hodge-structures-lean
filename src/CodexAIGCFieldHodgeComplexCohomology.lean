import CodexAIGCFieldCoefficientHodgeComplex

/-! Actual field HC cohomology has the defining pure Hodge structure, with
its native induced F transported through the proved augmented comparison.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldCoefficientHodgeComplex
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {m : ℤ} (H : FieldCoefficientHodgeComplex K m)

def cohomologyPure (n : ℤ) :
    letI := H.cohomology_finite n
    RealPureHodgeStructure (ℝ ⊗[K] (H.source.complex.homology n)) (m+n) := by
  letI := H.cohomology_finite n
  exact { hodge := FieldCoefficientHodgeComplexData.realInducedFiltration H.comparison H.comparison_iso n
          opposed := H.cohomology_pure n }

def cohomologyHodge (n : ℤ) :
    letI := H.cohomology_finite n
    CoefficientHodgeStructure K (H.source.complex.homology n) := by
  letI := H.cohomology_finite n
  exact { realHodge := RealHodgeStructure.ofPure (H.cohomologyPure n) }

theorem cohomologyHodge_isWeight (n : ℤ) :
    letI := H.cohomology_finite n
    (H.cohomologyHodge n).IsWeight (m+n) := by
  letI := H.cohomology_finite n
  exact RealHodgeStructure.ofPure_isWeight _

theorem cohomologyHodge_native_step (n p : ℤ) :
    letI := H.cohomology_finite n
    ((H.cohomologyHodge n).hodge.step p).map
      (FieldCoefficientHodgeComplexData.cohomologyEquiv H.comparison H.comparison_iso n).toLinearMap =
        (H.native.cohomologyFiltration n).step p := by
  letI := H.cohomology_finite n
  let e := FieldCoefficientHodgeComplexData.cohomologyEquiv H.comparison H.comparison_iso n
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  change CoefficientRealification.complexEquiv.symm (e.symm x) ∈
    (RealHodgeStructure.ofPure (H.cohomologyPure n)).hodge.step p ↔
      x ∈ (H.native.cohomologyFiltration n).step p
  rw [RealHodgeStructure.ofPure_hodge_step]
  change e (CoefficientRealification.complexEquiv
    (CoefficientRealification.complexEquiv.symm (e.symm x))) ∈
      (H.native.cohomologyFiltration n).step p ↔ _
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

 theorem native_cohomology_finiteDimensional (n : ℤ) :
    FiniteDimensional ℂ (H.native.complex.homology n) := by
  letI := H.cohomology_finite n
  let e := FieldCoefficientHodgeComplexData.cohomologyEquiv H.comparison H.comparison_iso n
  exact FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
end CodexAIGC.MixedHodge.FieldCoefficientHodgeComplex