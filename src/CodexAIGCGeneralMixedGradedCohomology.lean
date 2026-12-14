import CodexAIGCGeneralCoefficientMixedHodgeComplex
import CodexAIGCFieldHodgeComplexCohomology

/-! The actual graded HC cohomology purity and native F correspondence.
This is E1 input to the 3.18 proof, not a total-cohomology MHS assumption.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

def gradedCohomologyPure (a n : ℤ) :
    letI := H.graded_cohomology_finite a n
    letI := (H.weightGradedHodgeComplex a).cohomology_finite n
    RealPureHodgeStructure
      (ℝ ⊗[CanonicalRationalization.Carrier R] ((H.rationalized.graded a).complex.homology n))
      (a+n) := (H.weightGradedHodgeComplex a).cohomologyPure n

theorem graded_native_hodge_step (a n p : ℤ) :
    letI := H.graded_cohomology_finite a n
    letI := (H.weightGradedHodgeComplex a).cohomology_finite n
    (((H.weightGradedHodgeComplex a).cohomologyHodge n).hodge.step p).map
      (FieldCoefficientHodgeComplexData.cohomologyEquiv
        (WeightedSourceComparison.graded H.rationalized H.native H.secondComparison a)
        (H.secondComparison_graded_iso a) n).toLinearMap =
      ((H.native.nativeGraded a).cohomologyFiltration n).step p :=
  (H.weightGradedHodgeComplex a).cohomologyHodge_native_step n p
end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex