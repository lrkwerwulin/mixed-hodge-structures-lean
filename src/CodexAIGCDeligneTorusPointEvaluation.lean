import CodexAIGCSplitTorusComodule
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Analysis.Complex.Basic

/-! Actual complex points of the split Deligne torus evaluate its coordinate
Hopf algebra. Negative powers are meaningful because both coordinates are units. -/
noncomputable section
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
abbrev Points := ℂˣ × ℂˣ

def latticeUnitCharacter (z : Points) : Multiplicative (ℤ × ℤ) →* ℂˣ where
  toFun i := z.1 ^ (Multiplicative.toAdd i).1 * z.2 ^ (Multiplicative.toAdd i).2
  map_one' := by simp
  map_mul' := by
    intro i j
    change z.1 ^ (i.toAdd.1 + j.toAdd.1) * z.2 ^ (i.toAdd.2 + j.toAdd.2) =
      (z.1 ^ i.toAdd.1 * z.2 ^ i.toAdd.2) * (z.1 ^ j.toAdd.1 * z.2 ^ j.toAdd.2)
    rw [zpow_add, zpow_add]
    ac_rfl

def evaluation (z : Points) : SplitTorus.CoordinateAlgebra ℂ (ℤ × ℤ) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (ℤ × ℤ) ((Units.coeHom ℂ).comp (latticeUnitCharacter z))

@[simp] theorem evaluation_character (z : Points) (i : ℤ × ℤ) :
    evaluation z (SplitTorus.character ℂ (ℤ × ℤ) i) =
      (z.1 : ℂ) ^ i.1 * (z.2 : ℂ) ^ i.2 := by
  simp [evaluation, SplitTorus.character, AddMonoidAlgebra.lift_single, latticeUnitCharacter]

@[simp] theorem evaluation_one_character (i : ℤ × ℤ) :
    evaluation 1 (SplitTorus.character ℂ (ℤ × ℤ) i) = 1 := by simp

theorem evaluation_mul_character (z t : Points) (i : ℤ × ℤ) :
    evaluation (z*t) (SplitTorus.character ℂ (ℤ × ℤ) i) =
      evaluation z (SplitTorus.character ℂ (ℤ × ℤ) i) *
        evaluation t (SplitTorus.character ℂ (ℤ × ℤ) i) := by
  simp only [evaluation_character, Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_zpow]
  ring

end CodexAIGC.MixedHodge.ComplexDeligneTorus
