import CodexAIGCGeneralMixedGradedCohomologyClasses
import CodexAIGCFieldAmbientGradedFiltration

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

local instance cohomologyNumeratorCppFlat : Module.Flat (CanonicalRationalization.Carrier R) ℂ :=
  RingHom.flat_algebraMap_iff.mp
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K:=CanonicalRationalization.Carrier R))

def cohomologyNumeratorScalarEquiv (a n : ℤ) :
    ℂ ⊗[CanonicalRationalization.Carrier R] (H.rationalized.weighted.cohomologyWeight n).step a ≃ₗ[ℂ]
      (H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a :=
  (Submodule.toBaseChange.toLinearEquiv ℂ ((H.rationalized.weighted.cohomologyWeight n).step a)).trans
    ((H.cohomologyScalarEquiv n).ofSubmodules
      (((H.rationalized.weighted.cohomologyWeight n).step a).baseChange ℂ)
      ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a)
      (H.cohomologyScalarEquiv_weight_exact n a))

theorem cohomologyNumeratorScalarEquiv_value (a n : ℤ)
    (x : ℂ ⊗[CanonicalRationalization.Carrier R] (H.rationalized.weighted.cohomologyWeight n).step a) :
    (H.cohomologyNumeratorScalarEquiv a n x).val =
      H.cohomologyScalarEquiv n (((H.rationalized.weighted.cohomologyWeight n).step a).subtype.baseChange ℂ x) := rfl

theorem cohomologyNumeratorScalarEquiv_tmul (a n : ℤ) (z : ℂ)
    (x : (H.rationalized.weighted.cohomologyWeight n).step a) :
    H.cohomologyNumeratorScalarEquiv a n (z ⊗ₜ[CanonicalRationalization.Carrier R] x) =
      H.nativeCohomologyWeightLift a n z x := by
  apply Subtype.ext
  exact (H.cohomologyNumeratorScalarEquiv_value a n _).trans
    ((congrArg (H.cohomologyScalarEquiv n) (LinearMap.baseChange_tmul _ z x)).trans
      (H.nativeCohomologyWeightLift_value a n z x).symm)

theorem gradedCohomologyProjection_square (a n : ℤ) :
    (H.gradedCohomologyScalarEquiv a n).toLinearMap.comp
      (FieldAmbientGraded.complexGradedProjection
        ((H.rationalized.weighted.cohomologyWeight n).step a)
        ((H.rationalized.weighted.cohomologyWeight n).step (a-1))) =
    (gradedClass ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a)
      ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step (a-1))).comp
        (H.cohomologyNumeratorScalarEquiv a n).toLinearMap := by
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z x =>
    change H.gradedCohomologyScalarEquiv a n
      (FieldAmbientGraded.complexGradedProjection _ _ (z ⊗ₜ[CanonicalRationalization.Carrier R] x)) = _
    exact (congrArg (H.gradedCohomologyScalarEquiv a n)
      (FieldAmbientGraded.complexGradedProjection_tmul _ _ z x)).trans
      ((H.gradedCohomologyScalarEquiv_class a n z x).trans
        (congrArg (gradedClass
          ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a)
          ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step (a-1)))
          (H.cohomologyNumeratorScalarEquiv_tmul a n z x).symm))

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
