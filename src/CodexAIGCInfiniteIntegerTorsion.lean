import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
noncomputable section
namespace CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
open scoped DirectSum
abbrev InfiniteTwoTorsion := ⨁ _ : ℕ, ZMod 2

/-- Genuine distinct coordinate vectors in the infinite torsion module. -/
def coordinateUnit (i : ℕ) : InfiniteTwoTorsion :=
  DirectSum.lof ℤ ℕ (fun _ => ZMod 2) i 1

theorem coordinateUnit_injective : Function.Injective coordinateUnit := by
  intro i j h
  by_contra hij
  have hc := congrArg (DirectSum.component ℤ ℕ (fun _ => ZMod 2) i) h
  simp [coordinateUnit, DirectSum.component.of, Ne.symm hij] at hc

/-- A concrete non-finite-generated integer module, retaining its actual torsion. -/
theorem infiniteTwoTorsion_not_finite : ¬ Module.Finite ℤ InfiniteTwoTorsion := by
  intro h
  letI := h
  letI : Module.Finite (ZMod 2) InfiniteTwoTorsion :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod 2) InfiniteTwoTorsion
  letI : Finite InfiniteTwoTorsion := Module.finite_of_finite (R := ZMod 2)
  letI : Finite ℕ := Finite.of_injective coordinateUnit coordinateUnit_injective
  exact not_finite ℕ
end CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
