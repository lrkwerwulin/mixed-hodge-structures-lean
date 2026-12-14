import CodexAIGCIntegerRawTensorHomology
import CodexAIGCIntegerSumSequence
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
open CategoryTheory HomologicalComplex
open scoped DirectSum

/-- This is the acyclicity of the actual non-free representative, not a claim about
which representatives are permitted by the book's free-cochain convention. -/
theorem integerCochainNat_exact (n : ℕ) : integerCochainNat.ExactAt n := by
  rcases n with _ | _ | _ | n
  · rw [integerCochainNat.exactAt_iff' 0 0 1
      ((ComplexShape.up ℕ).prev_eq_self' 0 (by intro k hk; change k + 1 = 0 at hk; omega))
      ((ComplexShape.up ℕ).next_eq' (by decide))]
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    change integerInclusion x = 0 at hx
    have hx0 : x = 0 := integerInclusion_injective (by simpa using hx)
    subst x
    exact ⟨0, by simp⟩
  · rw [integerCochainNat.exactAt_iff' 0 1 2 ((ComplexShape.up ℕ).prev_eq' (by decide)) ((ComplexShape.up ℕ).next_eq' (by decide))]
    change integerSequence.Exact
    exact integerSequence_shortExact.exact
  · rw [integerCochainNat.exactAt_iff' 1 2 3 ((ComplexShape.up ℕ).prev_eq' (by decide)) ((ComplexShape.up ℕ).next_eq' (by decide))]
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x _
    change ∃ y : ℚ, integerLattice.mkQ y = x
    exact integerLattice.mkQ_surjective x
  · apply HomologicalComplex.ExactAt.of_isZero
    letI : Subsingleton (integerCochainNat.X (n + 3)) := by
      change Subsingleton PUnit
      infer_instance
    exact ModuleCat.isZero_of_subsingleton _

theorem integerCochain_exact (n : ℤ) : integerCochain.ExactAt n := by
  by_cases hn : 0 ≤ n
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hn
    subst n
    exact (integerCochainNat.extend_exactAt_iff (ComplexShape.embeddingUpIntGE 0)
      (by simp [ComplexShape.embeddingUpIntGE])).mpr (integerCochainNat_exact i)
  · apply HomologicalComplex.ExactAt.of_isZero
    exact integerCochainNat.isZero_extend_X (ComplexShape.embeddingUpIntGE 0) n
      (by intro i; simp only [ComplexShape.embeddingUpIntGE_f]; omega)

/-- Direct sums preserve exactness here by their genuine coordinate kernel/range formulas. -/
theorem ringDirectSum_exactAt {I : Type} [DecidableEq I]
    (C : I → CochainComplex (ModuleCat ℤ) ℤ) (n : ℤ)
    (h : ∀ i, (C i).ExactAt n) : (RingDirectSum.complex C).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff]
  intro x hx
  letI : Module ℤ (⨁ i, (C i).X ((ComplexShape.up ℤ).prev n)) := DirectSum.instModule
  letI : Module ℤ (⨁ i, (C i).X n) := DirectSum.instModule
  letI : Module ℤ (⨁ i, (C i).X ((ComplexShape.up ℤ).next n)) := DirectSum.instModule
  let f := DirectSum.lmap (fun i => (C i |>.d ((ComplexShape.up ℤ).prev n) n).hom)
  let g := DirectSum.lmap (fun i => (C i |>.d n ((ComplexShape.up ℤ).next n)).hom)
  have he : LinearMap.range f = LinearMap.ker g := by
    dsimp only [f, g]
    rw [DirectSum.range_lmap, DirectSum.ker_lmap]
    have hh : ∀ i, LinearMap.range ((C i).d ((ComplexShape.up ℤ).prev n) n).hom =
        LinearMap.ker ((C i).d n ((ComplexShape.up ℤ).next n)).hom := by
      intro i
      exact ((C i).sc n).moduleCat_exact_iff_range_eq_ker.mp (h i)
    simp_rw [hh]
  have hx' : x ∈ LinearMap.ker g := hx
  rw [← he] at hx'
  obtain ⟨y, hy⟩ := hx'
  exact ⟨y, hy⟩
theorem integerSumCochain_exact (n : ℤ) : integerSumCochain.ExactAt n :=
  ringDirectSum_exactAt (fun _ : ℕ => integerCochain) n (fun _ => integerCochain_exact n)

theorem integerSumCochain_homology_isZero (n : ℤ) :
    Limits.IsZero (integerSumCochain.homology n) :=
  (integerSumCochain.exactAt_iff_isZero_homology n).mp (integerSumCochain_exact n)
end CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
