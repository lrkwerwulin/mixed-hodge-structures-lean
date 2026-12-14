import CodexAIGCDeligneTorusRealCoordinates
import CodexAIGCDeligneTorusPointEvaluation

/-! Genuine real points (z, conjugate z) evaluate the actual invariant
real coordinate subalgebra in R. This is a point-level interface, not a
claim that the full real Hopf coproduct descent has already been built. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus

def realPointEmbedding : ℂˣ →* Points where
  toFun z := (z,star z)
  map_one' := by simp
  map_mul' _ _ := by simp

def pointConjugation (z : Points) : Points := (star z.2,star z.1)

@[simp] theorem pointConjugation_realPoint (z : ℂˣ) :
    pointConjugation (realPointEmbedding z) = realPointEmbedding z := by
  simp [pointConjugation,realPointEmbedding]

theorem evaluation_coordinateConjugation (z : Points) (f : CoordinateAlgebra) :
    evaluation z (coordinateConjugation f) = star (evaluation (pointConjugation z) f) := by
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero coordinateConjugation, map_zero (evaluation z),
      map_zero (evaluation (pointConjugation z)), star_zero]
  | add f g hf hg =>
    rw [map_add coordinateConjugation, map_add (evaluation z),
      map_add (evaluation (pointConjugation z)), star_add, hf, hg]
  | single i c =>
    rw [coordinateConjugation_single]
    simp [evaluation, AddMonoidAlgebra.lift_single, latticeUnitCharacter,
      pointConjugation, star_mul, star_zpow₀]
    ring

theorem evaluation_realCoordinates_real (z : ℂˣ) (a : realCoordinates) :
    ((evaluation (realPointEmbedding z) (a : CoordinateAlgebra)).re : ℂ) =
      evaluation (realPointEmbedding z) (a : CoordinateAlgebra) := by
  apply Complex.conj_eq_iff_re.mp
  have h := evaluation_coordinateConjugation (realPointEmbedding z) (a : CoordinateAlgebra)
  rw [a.property, pointConjugation_realPoint] at h
  exact h.symm

def realPointEvaluation (z : ℂˣ) : realCoordinates →ₐ[ℝ] ℝ where
  toFun a := (evaluation (realPointEmbedding z) (a : CoordinateAlgebra)).re
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp
  map_mul' a b := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, evaluation_realCoordinates_real,
      evaluation_realCoordinates_real, evaluation_realCoordinates_real]
    exact map_mul (evaluation (realPointEmbedding z)) (a : CoordinateAlgebra) (b : CoordinateAlgebra)
  commutes' r := by
    change (evaluation (realPointEmbedding z) (algebraMap ℝ CoordinateAlgebra r)).re = r
    simp [evaluation, AddMonoidAlgebra.lift_single, latticeUnitCharacter]

@[simp] theorem realPointEvaluation_complexification (z : ℂˣ) (a : realCoordinates) :
    (realPointEvaluation z a : ℂ) = evaluation (realPointEmbedding z) (a : CoordinateAlgebra) :=
  evaluation_realCoordinates_real z a

theorem evaluation_realPoint_character_swap (z : ℂˣ) (i : ℤ × ℤ) :
    evaluation (realPointEmbedding z) (SplitTorus.character ℂ (ℤ × ℤ) i.swap) =
      star (evaluation (realPointEmbedding z) (SplitTorus.character ℂ (ℤ × ℤ) i)) := by
  simp [evaluation_character,realPointEmbedding,star_mul,star_zpow₀]
end CodexAIGC.MixedHodge.ComplexDeligneTorus