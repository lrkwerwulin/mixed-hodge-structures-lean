import CodexAIGCGeneralCoefficientHodgeComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientHodgeComplex
open CategoryTheory Comparison
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {m : ℤ} (H : GeneralCoefficientHodgeComplex R m)

/-- Finiteness is on the original cohomology; its torsion is retained. -/
def cohomologyHodge (n : ℤ) :
    letI := H.cohomology_finite n
    CoefficientHodgeStructure R (H.source.complex.homology n) := by
  letI := H.cohomology_finite n
  let P : RealPureHodgeStructure (ℝ ⊗[R] (H.source.complex.homology n)) (m+n) :=
    { hodge := GeneralCoefficientHodgeComplexData.realInducedFiltration H.comparison H.comparison_iso n
      opposed := H.cohomology_pure n }
  exact { realHodge := RealHodgeStructure.ofPure P }

theorem cohomologyHodge_isWeight (n : ℤ) :
    letI := H.cohomology_finite n
    (H.cohomologyHodge n).IsWeight (m+n) := by
  letI := H.cohomology_finite n
  exact RealHodgeStructure.ofPure_isWeight _

/-- The actual Hodge filtration on the original cohomology identifies with
 the native induced filtration through the genuine augmentation. -/
theorem cohomologyHodge_native_step (n p : ℤ) :
    letI := H.cohomology_finite n
    ((H.cohomologyHodge n).hodge.step p).map
      (GeneralCoefficientHodgeComplexData.cohomologyEquiv H.comparison H.comparison_iso n).toLinearMap =
        (H.native.cohomologyFiltration n).step p := by
  letI := H.cohomology_finite n
  let e := GeneralCoefficientHodgeComplexData.cohomologyEquiv H.comparison H.comparison_iso n
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  change CoefficientRealification.complexEquiv.symm (e.symm x) ∈
    (H.cohomologyHodge n).realHodge.hodge.step p ↔ x ∈ (H.native.cohomologyFiltration n).step p
  change CoefficientRealification.complexEquiv.symm (e.symm x) ∈
    (RealHodgeStructure.ofPure
      ({ hodge := GeneralCoefficientHodgeComplexData.realInducedFiltration H.comparison H.comparison_iso n
         opposed := H.cohomology_pure n } :
        RealPureHodgeStructure (ℝ ⊗[R] (H.source.complex.homology n)) (m+n))).hodge.step p ↔ _
  rw [RealHodgeStructure.ofPure_hodge_step]
  change e (CoefficientRealification.complexEquiv
    (CoefficientRealification.complexEquiv.symm (e.symm x))) ∈
      (H.native.cohomologyFiltration n).step p ↔ _
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

/-- Finite dimensional native cohomology follows from finite ORIGINAL
cohomology and the genuine scalar-extended comparison, not from finite terms. -/
theorem native_cohomology_finiteDimensional (n : ℤ) :
    FiniteDimensional ℂ (H.native.complex.homology n) := by
  letI := H.cohomology_finite n
  let e := GeneralCoefficientHodgeComplexData.cohomologyEquiv H.comparison H.comparison_iso n
  exact FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
variable [HasDerivedCategory (ModuleCat ℂ)]
/-- The whole actual augmented comparison is invertible in the derived
category, derived from its genuine cohomology comparison, not an input field. -/
def augmentedDerivedIso :
    DerivedCategory.Q.obj ((extendBoundedCochain (algebraMap R ℂ)).obj H.source).complex ≅
      DerivedCategory.Q.obj H.native.complex :=
  H.comparison.augmentedDerivedIso (CanonicalRationalization.complex_algebraMap_flat R) H.comparison_iso
end CodexAIGC.MixedHodge.GeneralCoefficientHodgeComplex