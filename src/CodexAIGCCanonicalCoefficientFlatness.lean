import CodexAIGCCanonicalRationalization
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.RingHom.Flat

/-! Complex coefficient extension is flat in the actual source rationalization
field scope. Flatness is derived by localization, base change and composition,
and need not be added as an independent Hodge-complex hypothesis. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CanonicalRationalization
variable (R : Subring ℝ) [HasField R]

omit [HasField R] in
theorem rationalization_flat : Module.Flat R (Carrier R) := by
  letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  exact inferInstanceAs (Module.Flat R (R ⊗[ℤ] ℚ))

theorem real_flat : Module.Flat R ℝ := by
  letI := rationalization_flat R
  letI : Module.Free (Carrier R) ℝ := Module.Free.of_divisionRing (Carrier R) ℝ
  letI : Module.Flat (Carrier R) ℝ := Module.Flat.of_free
  exact Module.Flat.trans R (Carrier R) ℝ

theorem complex_flat : Module.Flat R ℂ := by
  letI := rationalization_flat R
  letI : Module.Free (Carrier R) ℂ := Module.Free.of_divisionRing (Carrier R) ℂ
  letI : Module.Flat (Carrier R) ℂ := Module.Flat.of_free
  exact Module.Flat.trans R (Carrier R) ℂ

theorem complex_algebraMap_flat : (algebraMap R ℂ).Flat :=
  RingHom.flat_algebraMap_iff.mpr (complex_flat R)

end CodexAIGC.MixedHodge.CanonicalRationalization
