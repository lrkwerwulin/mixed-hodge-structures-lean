import CodexAIGCDeligneTorusRealPointEvaluation
import CodexAIGCDeligneTorusRealTensorEmbedding

/-! The invariant real coordinate algebra inherits the native counit and
antipode as genuine real linear maps. Their inclusion squares are derived
from the coefficient conjugation and index swap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus

theorem coordinate_counit_eq_evaluation_one (f : CoordinateAlgebra) :
    Coalgebra.counit (R := ℂ) f = evaluation 1 f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | single i c =>
    simp [AddMonoidAlgebra.counit_single,evaluation,
      AddMonoidAlgebra.lift_single,latticeUnitCharacter]

def realCoordinateCounit : realCoordinates →ₗ[ℝ] ℝ :=
  (realPointEvaluation 1).toLinearMap

theorem realCoordinateCounit_complexification (a : realCoordinates) :
    (realCoordinateCounit a : ℂ) = Coalgebra.counit (R := ℂ) (a : CoordinateAlgebra) := by
  rw [coordinate_counit_eq_evaluation_one]
  change (realPointEvaluation 1 a : ℂ) = _
  simpa only [map_one] using realPointEvaluation_complexification 1 a

theorem coordinate_antipode_conjugation (f : CoordinateAlgebra) :
    coordinateConjugation (HopfAlgebra.antipode ℂ f) =
      HopfAlgebra.antipode ℂ (coordinateConjugation f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | single i c =>
    simp [AddMonoidAlgebra.antipode_single,coordinateConjugation_single]

def realCoordinateAntipodeAmbient : realCoordinates →ₗ[ℝ] CoordinateAlgebra :=
  ((HopfAlgebra.antipode ℂ : CoordinateAlgebra →ₗ[ℂ] CoordinateAlgebra).restrictScalars ℝ).comp
    realCoordinates.val.toLinearMap

theorem realCoordinateAntipodeAmbient_fixed (a : realCoordinates) :
    realCoordinateAntipodeAmbient a ∈ realCoordinates := by
  change coordinateConjugation (HopfAlgebra.antipode ℂ (a : CoordinateAlgebra)) = _
  rw [coordinate_antipode_conjugation,a.property]
  rfl

def realCoordinateAntipode : realCoordinates →ₗ[ℝ] realCoordinates :=
  realCoordinateAntipodeAmbient.codRestrict realCoordinates.toSubmodule
    realCoordinateAntipodeAmbient_fixed

@[simp] theorem realCoordinateAntipode_coe (a : realCoordinates) :
    (realCoordinateAntipode a : CoordinateAlgebra) =
      HopfAlgebra.antipode ℂ (a : CoordinateAlgebra) := rfl

end CodexAIGC.MixedHodge.ComplexDeligneTorus
