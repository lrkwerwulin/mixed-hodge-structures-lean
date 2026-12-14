import CodexAIGCGeneralMixedTateCohomologyHodge
import CodexAIGCGeneralMixedTateCohomologyWeight
import CodexAIGCCanonicalMixedLiteralTateHodge
import CodexAIGCGeneralMixedTateCohomologyCarrier
import CodexAIGCRationalizedMixedIsomorphisms

/-! Prepared: actual original-coefficient Tate cohomology morphism to the
independent retained-module Tate structure. No output preservation is input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]

theorem literalTateCohomologyTensorEquiv_basis_linear
    (H : GeneralCoefficientMixedHodgeComplex R) (k n : ℤ) :
    (IntegerTateTensor.basisEquiv R k (H.source.complex.homology n)).toLinearMap.comp
      (H.literalTateCohomologyTensorEquiv k n).toLinearMap =
    (HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso R k H.source).hom n).hom := by
  apply LinearMap.ext
  intro x
  exact literalTateCohomologyTensorEquiv_basis H k n x

def literalTateCohomologyMorphism (H : GeneralCoefficientMixedHodgeComplex R) (k n : ℤ) :
    letI := H.cohomology_finite n
    letI := (H.literalTate k).cohomology_finite n
    RationalizedCoefficientMixedHodgeMorphism ((H.literalTate k).cohomologyMixed n)
      (CanonicalMixedTate.literalTate R k (H.source.complex.homology n) (H.cohomologyMixed n)) := by
  letI := H.cohomology_finite n
  letI := (H.literalTate k).cohomology_finite n
  let E := H.literalTateCohomologyTensorEquiv k n
  let b := (IntegerTateTensor.basisEquiv R k (H.source.complex.homology n)).toLinearMap
  let B := (HomologicalComplex.homologyMap (IntegerTateTensor.boundedBasisIso R k H.source).hom n).hom
  have hb : b.comp E.toLinearMap = B := literalTateCohomologyTensorEquiv_basis_linear H k n
  have hbK := congrArg (fun f => f.baseChange (CanonicalRationalization.Carrier R)) hb
  rw [LinearMap.baseChange_comp] at hbK
  have hbC := congrArg (fun f => f.baseChange ℂ) hb
  rw [LinearMap.baseChange_comp] at hbC
  refine { linear := E.toLinearMap, weight_preserves := ?_, hodge_preserves := ?_ }
  · intro m
    rintro y ⟨x,hx,rfl⟩
    change b.baseChange (CanonicalRationalization.Carrier R) (E.toLinearMap.baseChange
      (CanonicalRationalization.Carrier R) x) ∈ (H.cohomologyMixed n).weight.step (m+2*k)
    change (b.baseChange (CanonicalRationalization.Carrier R)).comp
      (E.toLinearMap.baseChange (CanonicalRationalization.Carrier R)) x ∈ _
    rw [hbK]
    rw [literalTate_cohomologyMixed_weight_step] at hx
    exact hx
  · apply (RationalizedCoefficientMixedHodgeMorphism.hodge_preserves_iff_direct _).mpr
    intro p
    rintro y ⟨x,hx,rfl⟩
    rw [CanonicalMixedTate.literalTate_hodge_step]
    change b.baseChange ℂ (E.toLinearMap.baseChange ℂ x) ∈ (H.cohomologyMixed n).hodge.step (p+k)
    change (b.baseChange ℂ).comp (E.toLinearMap.baseChange ℂ) x ∈ _
    rw [hbC]
    rw [literalTate_cohomologyMixed_hodge_step] at hx
    exact hx

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex