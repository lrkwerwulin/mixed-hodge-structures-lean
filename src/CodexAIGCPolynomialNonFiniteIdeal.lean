import CodexAIGCRationalNotFiniteInteger
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Finiteness.Ideal

/-! An explicit non-finitely-generated ideal of Z + X Q[X].
The first coefficient on the zero-constant ideal is a surjective
semilinear map to the actual integer module Q. -/
noncomputable section
namespace CodexAIGC.MixedHodge.PolynomialNonFiniteIdeal
open Polynomial

def ring : Subring ℚ[X] where
  carrier := {p | ∃ n : ℤ, p.coeff 0 = (n : ℚ)}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro p q ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m+n, by simp only [coeff_add, hm, hn, Int.cast_add]⟩
  mul_mem' := by
    rintro p q ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m*n, by simp only [mul_coeff_zero, hm, hn, Int.cast_mul]⟩
  neg_mem' := by
    rintro p ⟨n, hn⟩
    exact ⟨-n, by simp only [coeff_neg, hn, Int.cast_neg]⟩

def constantInteger (p : ring) : ℤ := Classical.choose p.property

theorem constantInteger_spec (p : ring) :
    (constantInteger p : ℚ) = p.val.coeff 0 :=
  (Classical.choose_spec p.property).symm

def constantIntegerHom : ring →+* ℤ where
  toFun := constantInteger
  map_zero' := by
    apply Int.cast_injective (α := ℚ)
    rw [constantInteger_spec]
    simp
  map_one' := by
    apply Int.cast_injective (α := ℚ)
    rw [constantInteger_spec]
    simp
  map_add' p q := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, constantInteger_spec, constantInteger_spec, constantInteger_spec]
    exact coeff_add p.val q.val 0
  map_mul' p q := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, constantInteger_spec, constantInteger_spec, constantInteger_spec]
    exact mul_coeff_zero p.val q.val

theorem constantIntegerHom_surjective : Function.Surjective constantIntegerHom := by
  intro n
  refine ⟨⟨C (n : ℚ), ⟨n, by simp⟩⟩, ?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [show (constantIntegerHom _ : ℚ) = _ from constantInteger_spec _]
  simp

instance : RingHomSurjective constantIntegerHom := ⟨constantIntegerHom_surjective⟩

def ideal : Ideal ring := RingHom.ker constantIntegerHom

theorem ideal_coeff_zero (p : ideal) : p.val.val.coeff 0 = 0 := by
  have h : constantIntegerHom p.val = 0 := p.property
  have hs := constantInteger_spec p.val
  change (constantIntegerHom p.val : ℚ) = p.val.val.coeff 0 at hs
  rw [h, Int.cast_zero] at hs
  exact hs.symm

def firstCoefficient : ideal →ₛₗ[constantIntegerHom] ℚ where
  toFun p := p.val.val.coeff 1
  map_add' p q := coeff_add p.val.val q.val.val 1
  map_smul' a p := by
    change (a.val * p.val.val).coeff 1 = (constantIntegerHom a) • p.val.val.coeff 1
    rw [zsmul_eq_mul, mul_coeff_one, ideal_coeff_zero, mul_zero, add_zero]
    rw [show (constantIntegerHom a : ℚ) = a.val.coeff 0 from constantInteger_spec a]

theorem firstCoefficient_surjective : Function.Surjective firstCoefficient := by
  intro q
  let p : ring := ⟨C q * X, ⟨0, by simp⟩⟩
  have hp : p ∈ ideal := by
    change constantIntegerHom p = 0
    apply Int.cast_injective (α := ℚ)
    rw [show (constantIntegerHom p : ℚ) = _ from constantInteger_spec p]
    simp [p]
  refine ⟨⟨p, hp⟩, ?_⟩
  change (C q * X).coeff 1 = q
  simp

theorem ideal_not_fg : ¬ ideal.FG := by
  intro h
  letI : Module.Finite ring ideal := Module.Finite.iff_fg.mpr h
  exact rational_not_finite_integer
    (Module.Finite.of_surjective firstCoefficient firstCoefficient_surjective)

end CodexAIGC.MixedHodge.PolynomialNonFiniteIdeal
