import CodexAIGCGeneralMixedHodgeComplexCategories
import CodexAIGCGeneralMixedCohomologyFinite
import CodexAIGCCoefficientAugmentedNaturality
import CodexAIGCGenericHomologyComparison

/-! Prepared actual first-comparison naturality, retaining both raw comparison diagrams. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex.Hom
open CategoryTheory Comparison
open scoped TensorProduct
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {H G : GeneralCoefficientMixedHodgeComplex R} (f : Hom H G)

theorem rationalizedCohomologyEquiv_naturality (n : ℤ)
    (x : CanonicalRationalization.Carrier R ⊗[R] H.source.complex.homology n) :
    G.rationalizedCohomologyEquiv n
      ((HomologicalComplex.homologyMap f.source n).hom.baseChange
        (CanonicalRationalization.Carrier R) x) =
    f.rationalized.cohomologyLinear n (H.rationalizedCohomologyEquiv n x) := by
  have hs := SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap_square
    (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R)
    f.firstComparison (BoundedWeightedCochain.forget.map f.rationalized) f.first_target n
  rw [f.first_source] at hs
  let T := NativeScalarExtension.tensorEquiv
    (S:=CanonicalRationalization.Carrier R) (H.source.complex.homology n)
  have he := congrArg (fun a => a (T.symm x)) hs
  have ht := NativeScalarExtension.tensorEquiv_naturality
    (S:=CanonicalRationalization.Carrier R) (HomologicalComplex.homologyMap f.source n)
    (T.symm x)
  dsimp only [T] at ht
  simp only [LinearEquiv.apply_symm_apply] at ht
  have hi := congrArg (NativeScalarExtension.tensorEquiv
    (S:=CanonicalRationalization.Carrier R) (G.source.complex.homology n)).symm ht
  simp only [LinearEquiv.symm_apply_apply] at hi
  have hi' := congrArg (G.firstComparison.augmentedCohomologyMap
    (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R) n) hi
  have h := hi'.symm.trans he
  rw [f.rationalized.cohomologyLinear_eq_homologyMap n]
  exact h

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex.Hom