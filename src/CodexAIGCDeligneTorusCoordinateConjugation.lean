import CodexAIGCComplexDeligneTorusBigrading
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Coordinate descent for the Deligne torus: conjugate actual complex
coefficients and interchange the two Laurent character indices. The
result is a real algebra automorphism and is conjugate-semilinear over C.
The tensor-semilinear comultiplication square is a separate interface. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus

def indexSwap : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv := Prod.swap_swap
  right_inv := Prod.swap_swap
  map_add' _ _ := rfl

/-- Genuine conjugation of coefficients followed by swapping the two
character variables; built from actual group-algebra equivalences. -/
def coordinateConjugation : CoordinateAlgebra ≃ₐ[ℝ] CoordinateAlgebra :=
  (AddMonoidAlgebra.mapAlgEquiv ℝ (ℤ × ℤ) Complex.conjAe).trans
    (AddMonoidAlgebra.domCongr ℝ ℂ indexSwap)

@[simp] theorem coordinateConjugation_apply (f : CoordinateAlgebra) (i : ℤ × ℤ) :
    coordinateConjugation f i = star (f i.swap) := by
  simp [coordinateConjugation, AddMonoidAlgebra.mapAlgEquiv,
    indexSwap]

@[simp] theorem coordinateConjugation_single (i : ℤ × ℤ) (z : ℂ) :
    coordinateConjugation (Finsupp.single i z) = Finsupp.single i.swap (star z) := by
  ext j
  simp only [coordinateConjugation_apply, Finsupp.single_apply]
  by_cases h : i = j.swap
  · have hj : j = i.swap := by simpa using congrArg Prod.swap h.symm
    rw [if_pos hj.symm, if_pos h]
  · have hj : j ≠ i.swap := by
      intro he
      apply h
      simpa using congrArg Prod.swap he.symm
    rw [if_neg (Ne.symm hj), if_neg h]
    exact map_zero (starRingEnd ℂ)

@[simp] theorem coordinateConjugation_character (i : ℤ × ℤ) :
    coordinateConjugation (SplitTorus.character ℂ (ℤ × ℤ) i) =
      SplitTorus.character ℂ (ℤ × ℤ) i.swap := by
  simp [SplitTorus.character]

@[simp] theorem coordinateConjugation_involutive (f : CoordinateAlgebra) :
    coordinateConjugation (coordinateConjugation f) = f := by
  ext i
  simp

@[simp] theorem coordinateConjugation_mul (f g : CoordinateAlgebra) :
    coordinateConjugation (f*g) = coordinateConjugation f * coordinateConjugation g :=
  map_mul coordinateConjugation f g

@[simp] theorem coordinateConjugation_one : coordinateConjugation 1 = 1 :=
  map_one coordinateConjugation

@[simp] theorem coordinateConjugation_smul (z : ℂ) (f : CoordinateAlgebra) :
    coordinateConjugation (z • f) = star z • coordinateConjugation f := by
  ext i
  simp [coordinateConjugation_apply]

/-- Counit compatibility on actual additive generators. -/
theorem coordinateConjugation_counit_single (i : ℤ × ℤ) (z : ℂ) :
    Coalgebra.counit (R := ℂ) (coordinateConjugation (Finsupp.single i z)) =
      star (Coalgebra.counit (R := ℂ) (Finsupp.single i z : CoordinateAlgebra)) := by
  simp

/-- The two transformed character factors are the actual comultiplication
of the transformed character, before packaging tensor semilinearity. -/
theorem coordinateConjugation_comul_character (i : ℤ × ℤ) :
    Coalgebra.comul (R := ℂ)
      (coordinateConjugation (SplitTorus.character ℂ (ℤ × ℤ) i)) =
      coordinateConjugation (SplitTorus.character ℂ (ℤ × ℤ) i) ⊗ₜ[ℂ]
        coordinateConjugation (SplitTorus.character ℂ (ℤ × ℤ) i) := by
  simp only [coordinateConjugation_character, SplitTorus.character_comul]
end CodexAIGC.MixedHodge.ComplexDeligneTorus