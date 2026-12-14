import CodexAIGCKahlerMetricAdjoint
import CodexAIGCSl2Representation

/-! The pointwise exterior-algebra sl2 representation is constructed from
actual wedge and metric-adjoint contraction, with all brackets derived. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem frameBookRelations (b : PairedFrame n M) :
    BookRelations (frameLefschetzRaising b) (frameLefschetzLowering b)
      (frameDegreeCartan b) where
  ell_lambda := frame_lefschetz_bracket b
  ell_b := by
    change frameLefschetzRaising b * frameDegreeCartan b -
      frameDegreeCartan b * frameLefschetzRaising b = _
    rw [frame_raising_cartan_bracket]
    apply LinearMap.ext
    intro x
    change (-2 : ℝ) • (frameLefschetzRaising b x) = -((2 : ℝ) • frameLefschetzRaising b x)
    module
  lambda_b := by
    change frameLefschetzLowering b * frameDegreeCartan b -
      frameDegreeCartan b * frameLefschetzLowering b = _
    rw [frame_lowering_cartan_bracket]
    simp only [two_smul]

def frameRepresentation (b : PairedFrame n M) :
    RealSl2 →ₗ⁅ℝ⁆ Module.End ℝ (ExteriorAlgebra ℝ M) := (frameBookRelations b).toLieHom

@[simp] theorem frameRepresentation_ell (b : PairedFrame n M) :
    frameRepresentation b ell = frameLefschetzRaising b := (frameBookRelations b).toLieHom_ell
@[simp] theorem frameRepresentation_lambda (b : PairedFrame n M) :
    frameRepresentation b lambda = frameLefschetzLowering b := (frameBookRelations b).toLieHom_lambda
@[simp] theorem frameRepresentation_b (b : PairedFrame n M) :
    frameRepresentation b Sl2Lefschetz.b = frameDegreeCartan b := (frameBookRelations b).toLieHom_b

end CodexAIGC.MixedHodge.KahlerCovectorOperators