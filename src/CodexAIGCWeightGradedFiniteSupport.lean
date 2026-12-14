import CodexAIGCWeightedComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Data.Int.Interval

/-! Finite weight support in a fixed cochain degree. Only the weight bounds
in that degree are used; the complex need not have finite-dimensional terms
or a single weight interval valid in every degree. -/
noncomputable section
universe u v
namespace CodexAIGC.MixedHodge
open CategoryTheory

namespace IncreasingFiltration
variable {K : Type v} [Field K] {V : Type u} [AddCommGroup V] [Module K V]

theorem graded_subsingleton_outside_bounds (W : IncreasingFiltration K V)
    (a b m : ℤ) (ha : W.step a = ⊥) (hb : W.step b = ⊤)
    (hm : m ≤ a ∨ b < m) : Subsingleton (W.Graded m) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply eq_top_iff.mpr
  intro x _
  change (x : V) ∈ W.step (m - 1)
  cases hm with
  | inl h =>
    have hx : (x : V) ∈ (⊥ : Submodule K V) := by
      rw [← ha]
      exact W.monotone h x.property
    have hx0 : (x : V) = 0 := hx
    rw [hx0]
    exact Submodule.zero_mem _
  | inr h =>
    exact W.monotone (show b ≤ m - 1 by omega) (by rw [hb]; trivial)

theorem exists_finite_graded_support (W : IncreasingFiltration K V) :
    ∃ s : Finset ℤ, ∀ m, m ∉ s → Subsingleton (W.Graded m) := by
  obtain ⟨a, b, ha, hb⟩ := W.bounded
  refine ⟨Finset.Ioc a b, ?_⟩
  intro m hm
  apply W.graded_subsingleton_outside_bounds a b m ha hb
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hm
  exact hm

end IncreasingFiltration

namespace WeightedCochainComplex
variable {K : Type v} [Field K] (C : WeightedCochainComplex.{u} K)

theorem weightGraded_homology_subsingleton_of_term (m n : ℤ)
    (h : Subsingleton ((C.weightGraded m).X n)) :
    Subsingleton ((C.weightGraded m).homology n) := by
  apply ModuleCat.subsingleton_of_isZero
  exact ShortComplex.isZero_homology_of_isZero_X₂ ((C.weightGraded m).sc n)
    (ModuleCat.isZero_iff_subsingleton.mpr h)

/-- One finite interval controls both the actual graded term and its actual
mathlib cohomology in the specified degree. -/
theorem exists_finite_weightGraded_support (n : ℤ) :
    ∃ s : Finset ℤ, ∀ m, m ∉ s →
      Subsingleton ((C.weightGraded m).X n) ∧
      Subsingleton ((C.weightGraded m).homology n) := by
  obtain ⟨s, hs⟩ := (C.weight n).exists_finite_graded_support
  refine ⟨s, ?_⟩
  intro m hm
  have ht : Subsingleton ((C.weightGraded m).X n) := hs m hm
  exact ⟨ht, C.weightGraded_homology_subsingleton_of_term m n ht⟩

theorem exists_finite_weightGraded_homology_support (n : ℤ) :
    ∃ s : Finset ℤ, ∀ m, m ∉ s →
      Subsingleton ((C.weightGraded m).homology n) := by
  obtain ⟨s, hs⟩ := C.exists_finite_weightGraded_support n
  exact ⟨s, fun m hm => (hs m hm).2⟩

end WeightedCochainComplex
end CodexAIGC.MixedHodge
