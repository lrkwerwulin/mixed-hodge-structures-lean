import CodexAIGCPolynomialNonFiniteIdeal
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.Ring.Subring.Basic

/-! Existence of an actual real subring with a non-finitely-generated ideal.
Evaluation at a genuinely transcendental real number embeds the explicit
polynomial ring Z + X Q[X], and the ideal is transported by the actual
ring equivalence to its image. -/
noncomputable section
namespace CodexAIGC.MixedHodge.PolynomialNonFiniteIdeal
open Polynomial

theorem exists_transcendental_real : ∃ t : ℝ, Transcendental ℚ t := by
  by_contra h
  have hall : ∀ t : ℝ, IsAlgebraic ℚ t := by
    intro t
    by_contra ht
    exact h ⟨t, ht⟩
  have he : {t : ℝ | IsAlgebraic ℚ t} = Set.univ := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact hall t
  have hc := Algebraic.countable ℚ ℝ
  rw [he] at hc
  exact Set.not_countable_univ hc

def realRing (t : ℝ) : Subring ℝ := ring.map (Polynomial.aeval t).toRingHom

def realRingEquiv (t : ℝ) (ht : Transcendental ℚ t) : ring ≃+* realRing t :=
  ring.equivMapOfInjective (Polynomial.aeval t).toRingHom
    (transcendental_iff_injective.mp ht)

def realIdeal (t : ℝ) (ht : Transcendental ℚ t) : Ideal (realRing t) :=
  ideal.map (realRingEquiv t ht)

theorem realIdeal_not_fg (t : ℝ) (ht : Transcendental ℚ t) : ¬ (realIdeal t ht).FG := by
  intro h
  have hb := h.map (realRingEquiv t ht).symm.toRingHom
  change ((realIdeal t ht).map (realRingEquiv t ht).symm).FG at hb
  have he : (realIdeal t ht).map (realRingEquiv t ht).symm = ideal := by
    ext p
    rw [Ideal.map_symm, Ideal.mem_comap]
    exact Ideal.apply_mem_of_equiv_iff
  rw [he] at hb
  exact ideal_not_fg hb

theorem exists_real_subring_nonfinite_ideal :
    ∃ (R : Subring ℝ) (I : Ideal R), ¬ I.FG := by
  obtain ⟨t, ht⟩ := exists_transcendental_real
  exact ⟨realRing t, realIdeal t ht, realIdeal_not_fg t ht⟩

end CodexAIGC.MixedHodge.PolynomialNonFiniteIdeal
