import CodexAIGCPetersSteenbrinkCh02QuotientCharts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-! The weighted action in Example 2.42 and the zero-weight obstruction
to using the quotient of the whole punctured affine space. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open Topology

abbrev PuncturedCoordinates (ι : Type) := {x : ι → ℂ // x ≠ 0}

def weightedScale {ι : Type} (w : ι → ℕ) (t : ℂˣ) (x : ι → ℂ) : ι → ℂ :=
  fun i => (t : ℂ)^w i * x i

def weightedOrbit (ι : Type) (w : ι → ℕ) : Setoid (PuncturedCoordinates ι) where
  r x y := ∃ t : ℂˣ, y.val = weightedScale w t x.val
  iseqv := ⟨by intro x; exact ⟨1, by ext i; simp [weightedScale]⟩,
    by
      intro x y h
      obtain ⟨t, ht⟩ := h
      refine ⟨t⁻¹, ?_⟩
      rw [ht]
      ext i
      simp only [weightedScale, ← mul_assoc, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_pow, one_mul],
    by
      intro x y z h₁ h₂
      obtain ⟨t, ht⟩ := h₁
      obtain ⟨u, hu⟩ := h₂
      refine ⟨u * t, ?_⟩
      rw [hu, ht]
      ext i
      simp [weightedScale, mul_pow, mul_assoc]⟩

/-- The orbit space in the punctured-affine presentation. -/
abbrev weightedQuotient (ι : Type) (w : ι → ℕ) := Quotient (weightedOrbit ι w)

/-- For positive weights the orbit space carries the quotient atlas of
Example 2.42. The asserted homeomorphism is for the actual orbit quotient. -/
theorem example_2_42_positiveWeights (n : ℕ) (w : Fin (n+1) → ℕ)
    (hw : ∀ i, 0 < w i) :
    ∃ X : VManifold, X.dimension = n ∧ Nonempty (X.space ≃ₜ weightedQuotient _ w) := by
  sorry

def weightsZeroOne (i : Bool) : ℕ := if i then 1 else 0

private def coordinateLine (z : ℂ) : PuncturedCoordinates Bool :=
  ⟨fun i => if i then z else 1, by
    intro e
    have h : (1 : ℂ) = 0 := congrFun e false
    exact one_ne_zero h⟩

private theorem coordinateLine_continuous : Continuous coordinateLine := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  cases i
  · simpa using (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))
  · change Continuous (id : ℂ → ℂ)
    exact continuous_id

private theorem coordinateLine_in_orbit (z : ℂ) :
    (weightedOrbit Bool weightsZeroOne).r (coordinateLine 1) (coordinateLine z) ↔ z ≠ 0 := by
  constructor
  · rintro ⟨t, e⟩
    have hz : z = (t : ℂ) := by
      simpa [coordinateLine, weightedScale, weightsZeroOne] using congrFun e true
    exact hz.trans_ne (Units.ne_zero t)
  · intro hz
    refine ⟨Units.mk0 z hz, ?_⟩
    funext i
    cases i <;> simp [coordinateLine, weightedScale, weightsZeroOne]

/-- The weights (0,1) give a nonclosed orbit in the specified punctured
space. The actual orbit quotient fails even the T1 separation axiom. -/
theorem weights_zero_one_not_t1 : ¬ T1Space (weightedQuotient Bool weightsZeroOne) := by
  intro inst
  letI := inst
  let π : PuncturedCoordinates Bool → weightedQuotient Bool weightsZeroOne := Quotient.mk _
  have hπ : Continuous π := continuous_quotient_mk'
  have h : IsClosed ((π ∘ coordinateLine) ⁻¹' {π (coordinateLine 1)}) :=
    isClosed_singleton.preimage (hπ.comp coordinateLine_continuous)
  have he : (π ∘ coordinateLine) ⁻¹' {π (coordinateLine 1)} = ({(0 : ℂ)} : Set ℂ)ᶜ := by
    ext z
    change π (coordinateLine z) = π (coordinateLine 1) ↔ z ≠ 0
    exact ⟨fun hz => (coordinateLine_in_orbit z).1 (Quotient.exact hz.symm),
      fun hz => (Quotient.sound ((coordinateLine_in_orbit z).2 hz)).symm⟩
  rw [he] at h
  exact not_isOpen_singleton (0 : ℂ) (isClosed_compl_iff.mp h)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
