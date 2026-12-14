import CodexAIGCNativeFilteredSheafHodgeCategory
import CodexAIGCNativeSheafHodgeImageNaturality
import CodexAIGCNativeSheafComparisonMorphismCohomology
import CodexAIGCNativeGeneralSheafHodgeCohomology
import CodexAIGCCoefficientPureCriterion
import CodexAIGCCoefficientHodgeCategories

/-! Actual: genuine F-compatible HC arrows induce Hodge
morphisms on original-R hypercohomology, including its torsion. Preservation
follows from the native F-image square and actual canonical scalar mate;
no Hn preservation, strictness, or Hodge-morphism conclusion is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open CategoryTheory NativeSheafCoefficients NativeModuleSheaves NativeSheafFilteredComplexData
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {X : TopCat} {m : ℤ}

lemma NativeGeneralSheafHodgeComplex.cohomologyHodge_native_step
    (H : NativeGeneralSheafHodgeComplex R X m) (n p : ℤ) :
    ((H.cohomologyHodgeStructure n).hodge.step p).map
      (NativeGeneralSheafHodgeComplexData.cohomologyEquiv
        H.comparison H.comparison_induced_structure n).toLinearMap =
      (H.native.hypercohomologyHodge n).step p := by
  let e := NativeGeneralSheafHodgeComplexData.cohomologyEquiv
    H.comparison H.comparison_induced_structure n
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  change CoefficientRealification.complexEquiv.symm (e.symm x) ∈
    (H.cohomologyHodgeStructure n).realHodge.hodge.step p ↔
      x ∈ (H.native.hypercohomologyHodge n).step p
  rw [H.cohomologyHodgeStructure_real_hodge_step]
  change e (CoefficientRealification.complexEquiv
    (CoefficientRealification.complexEquiv.symm (e.symm x))) ∈
      (H.native.hypercohomologyHodge n).step p ↔ _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

namespace NativeFilteredSheafHodgeComplex.Hom
variable {H G : NativeFilteredSheafHodgeComplex R X m} (f : Hom H G)

lemma cohomologyEquiv_naturality (n : ℤ)
    (x : ℂ ⊗[R] ((hypercohomologyComparisonFunctor X R n).obj H.data.source)) :
    NativeGeneralSheafHodgeComplexData.cohomologyEquiv
      G.data.comparison G.data.comparison_induced_structure n
      (((hypercohomologyComparisonFunctor X R n).map f.raw.source).hom.baseChange ℂ x) =
    ((hypercohomologyComparisonFunctor X ℂ n).map f.raw.native).hom
      (NativeGeneralSheafHodgeComplexData.cohomologyEquiv
        H.data.comparison H.data.comparison_induced_structure n x) := by
  have hs := f.raw.scalarCohomology_square n
  have he := congrArg (fun a => a.hom
    ((NativeScalarExtension.tensorEquiv (S := ℂ)
      ((hypercohomologyComparisonFunctor X R n).obj H.data.source)).symm x)) hs
  have ht := NativeScalarExtension.tensorEquiv_naturality (S := ℂ)
    ((hypercohomologyComparisonFunctor X R n).map f.raw.source)
    ((NativeScalarExtension.tensorEquiv (S := ℂ)
      ((hypercohomologyComparisonFunctor X R n).obj H.data.source)).symm x)
  simp only [LinearEquiv.apply_symm_apply] at ht
  have hi := congrArg
    (NativeScalarExtension.tensorEquiv (S := ℂ)
      ((hypercohomologyComparisonFunctor X R n).obj G.data.source)).symm ht
  simp only [LinearEquiv.symm_apply_apply] at hi
  have hi' := congrArg
    (sourceLinearSheafHypercohomologyMate X (algebraMap R ℂ)
      (CanonicalRationalization.complex_algebraMap_flat R) G.data.comparison n).hom hi
  exact hi'.symm.trans he

def cohomologyHodgeMorphism (n : ℤ) :
    CoefficientHodgeMorphism (H.data.cohomologyHodgeStructure n)
      (G.data.cohomologyHodgeStructure n) := by
  apply CoefficientHodgeMorphism.ofFiltered (m+n)
    (H.data.cohomologyHodgeStructure_isWeight n)
    (G.data.cohomologyHodgeStructure_isWeight n)
    ((hypercohomologyComparisonFunctor X R n).map f.raw.source).hom
  intro p
  rintro y ⟨x, hx, rfl⟩
  let eH := NativeGeneralSheafHodgeComplexData.cohomologyEquiv
    H.data.comparison H.data.comparison_induced_structure n
  let eG := NativeGeneralSheafHodgeComplexData.cohomologyEquiv
    G.data.comparison G.data.comparison_induced_structure n
  have hh : eH x ∈ (H.data.native.hypercohomologyHodge n).step p := by
    rw [← H.data.cohomologyHodge_native_step n p]
    exact ⟨x, hx, rfl⟩
  have hg := f.filtered.cohomologyLinearMap_preserves n p ⟨eH x, hh, rfl⟩
  change ((hypercohomologyComparisonFunctor X ℂ n).map f.filtered.chainMap).hom
    (eH x) ∈ _ at hg
  rw [f.compatibility, ← f.cohomologyEquiv_naturality n x] at hg
  rw [← G.data.cohomologyHodge_native_step n p] at hg
  obtain ⟨z, hz, he⟩ := hg
  exact eG.injective he ▸ hz
end NativeFilteredSheafHodgeComplex.Hom

namespace NativeFilteredSheafHodgeComplex
def cohomologyFunctor (n : ℤ) : NativeFilteredSheafHodgeComplex R X m ⥤ CoefficientHodgeCat R where
  obj H := {
    carrier := (hypercohomologyComparisonFunctor X R n).obj H.data.source
    finite := H.data.cohomology_finite n
    hodge := H.data.cohomologyHodgeStructure n }
  map f := f.cohomologyHodgeMorphism n
  map_id H := by
    apply CoefficientHodgeMorphism.linear_ext
    exact congrArg ModuleCat.Hom.hom
      ((hypercohomologyComparisonFunctor X R n).map_id H.data.source)
  map_comp f g := by
    apply CoefficientHodgeMorphism.linear_ext
    exact congrArg ModuleCat.Hom.hom
      ((hypercohomologyComparisonFunctor X R n).map_comp f.raw.source g.raw.source)
end NativeFilteredSheafHodgeComplex
end CodexAIGC.MixedHodge
