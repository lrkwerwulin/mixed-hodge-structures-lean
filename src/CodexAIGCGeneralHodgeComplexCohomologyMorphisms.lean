import CodexAIGCGeneralHodgeComplexMorphisms
import CodexAIGCCoefficientAugmentedNaturality

/-! The original R-cohomology morphism is Hodge-linear by actual comparison
naturality and preservation of the native induced filtration.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientHodgeComplex.Hom
open CategoryTheory Comparison
open scoped TensorProduct
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {m : ℤ} {H G : GeneralCoefficientHodgeComplex R m} (f : Hom H G)

theorem cohomologyEquiv_naturality (n : ℤ)
    (x : ℂ ⊗[R] (H.source.complex.homology n)) :
    GeneralCoefficientHodgeComplexData.cohomologyEquiv G.comparison G.comparison_iso n
      ((HomologicalComplex.homologyMap f.source n).hom.baseChange ℂ x) =
    (HomologicalComplex.homologyMap f.native.chain n).hom
      (GeneralCoefficientHodgeComplexData.cohomologyEquiv H.comparison H.comparison_iso n x) := by
  have hs := SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap_square
    (CanonicalRationalization.complex_algebraMap_flat R) f.comparison
    f.native.toBounded f.comparison_target n
  rw [f.comparison_source] at hs
  have he := congrArg (fun a => a
    ((NativeScalarExtension.tensorEquiv (S:=ℂ) (H.source.complex.homology n)).symm x)) hs
  have ht := NativeScalarExtension.tensorEquiv_naturality (S:=ℂ)
    (HomologicalComplex.homologyMap f.source n)
    ((NativeScalarExtension.tensorEquiv (S:=ℂ) (H.source.complex.homology n)).symm x)
  simp only [LinearEquiv.apply_symm_apply] at ht
  have hi := congrArg
    (NativeScalarExtension.tensorEquiv (S:=ℂ) (G.source.complex.homology n)).symm ht
  simp only [LinearEquiv.symm_apply_apply] at hi
  have hi' := congrArg
    (G.comparison.augmentedCohomologyMap
      (CanonicalRationalization.complex_algebraMap_flat R) n) hi
  exact hi'.symm.trans he

def cohomologyHodgeMorphism (n : ℤ) :
    letI := H.cohomology_finite n
    letI := G.cohomology_finite n
    CoefficientHodgeMorphism (H.cohomologyHodge n) (G.cohomologyHodge n) := by
  letI := H.cohomology_finite n
  letI := G.cohomology_finite n
  apply SubringHodgeMorphism.ofFiltered (m+n)
    (H.cohomologyHodge_isWeight n) (G.cohomologyHodge_isWeight n)
    (HomologicalComplex.homologyMap f.source n).hom
  intro p
  rintro y ⟨x,hx,rfl⟩
  let eH := GeneralCoefficientHodgeComplexData.cohomologyEquiv H.comparison H.comparison_iso n
  let eG := GeneralCoefficientHodgeComplexData.cohomologyEquiv G.comparison G.comparison_iso n
  have hh : eH x ∈ (H.native.cohomologyFiltration n).step p := by
    rw [← H.cohomologyHodge_native_step n p]
    exact ⟨x,hx,rfl⟩
  have hg := f.native.cohomology_preserves n p ⟨eH x,hh,rfl⟩
  rw [← f.cohomologyEquiv_naturality n x] at hg
  rw [← G.cohomologyHodge_native_step n p] at hg
  obtain ⟨z,hz,he⟩ := hg
  exact eG.injective he ▸ hz
end CodexAIGC.MixedHodge.GeneralCoefficientHodgeComplex.Hom