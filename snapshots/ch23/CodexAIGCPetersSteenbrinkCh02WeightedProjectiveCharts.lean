import CodexAIGCPetersSteenbrinkCh02WeightedProjective
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! The actual affine slice and finite coordinate-root presentation
of a positive weighted projective space in Example 2.42. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open Topology

variable {ι : Type} (w : ι → ℕ)

abbrev WeightedSlice (j : ι) := {x : PuncturedCoordinates ι // x.val j = 1}

def weightedSliceOrbit (j : ι) : Setoid (WeightedSlice j) :=
  Setoid.comap Subtype.val (weightedOrbit ι w)

theorem weightedSliceOrbit_iff (j : ι) (x y : WeightedSlice j) :
    (weightedSliceOrbit w j).r x y ↔
      ∃ t : rootsOfUnity (w j) ℂ, y.val.val = weightedScale w t.val x.val.val := by
  change (∃ t : ℂˣ, y.val.val = weightedScale w t x.val.val) ↔ _
  constructor
  · rintro ⟨t, ht⟩
    have he := congrFun ht j
    have hpow : (t : ℂ) ^ w j = 1 := by
      simpa [weightedScale, x.property, y.property] using he.symm
    exact ⟨⟨t, (mem_rootsOfUnity' (w j) t).mpr hpow⟩, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t.val, ht⟩

/-- The actual open corresponding to the nonvanishing j-th coordinate. -/
def weightedChart (j : ι) : Set (weightedQuotient ι w) :=
  (Quotient.mk (weightedOrbit ι w)) '' {x : PuncturedCoordinates ι | x.val j ≠ 0}

theorem weightedChart_isOpen (j : ι) : IsOpen (weightedChart w j) := by
  sorry

/-- On a slice the projection to the weighted quotient is the chart
homeomorphism after quotienting by the genuine residual action. -/
theorem exists_weightedSliceChart (j : ι) (hj : 0 < w j) :
    ∃ e : Quotient (weightedSliceOrbit w j) ≃ₜ weightedChart w j,
      ∀ x : WeightedSlice j, (e (Quotient.mk _ x)).val = Quotient.mk _ x.val := by
  sorry

abbrev ordinaryProjectiveQuotient := weightedQuotient ι (fun _ => 1)

def puncturedPower (x : PuncturedCoordinates ι) : PuncturedCoordinates ι :=
  ⟨fun i => (x.val i) ^ w i, by
    intro h
    apply x.property
    funext i
    by_contra hi
    exact (pow_ne_zero (w i) hi) (congrFun h i)⟩

/-- The coordinate powers descend from ordinary projective space to
the actual weighted orbit quotient. -/
def projectiveCoordinatePower : ordinaryProjectiveQuotient (ι := ι) → weightedQuotient ι w :=
  Quotient.map (puncturedPower w) (by
    rintro a b ⟨t, h⟩
    refine ⟨t, ?_⟩
    funext i
    change (b.val i)^w i = (t : ℂ)^w i * (a.val i)^w i
    rw [show b.val i = (t : ℂ) * a.val i by simpa [weightedScale] using congrFun h i, mul_pow])

def projectiveFiniteOrbit : Setoid (ordinaryProjectiveQuotient (ι := ι)) :=
  Setoid.ker (projectiveCoordinatePower w)

/-- The fiber relation is the action of the actual product of root
groups, modulo ordinary scalar equivalence. -/
theorem projectiveFiniteOrbit_iff (hw : ∀ i, 0 < w i) (x y : PuncturedCoordinates ι) :
    (projectiveFiniteOrbit w).r (Quotient.mk _ x) (Quotient.mk _ y) ↔
      ∃ (t : ℂˣ) (g : ∀ i : ι, rootsOfUnity (w i) ℂ),
        ∀ i, y.val i = (t : ℂ) * (g i).val.val * x.val i := by
  sorry

/-- The identification of the two projective quotients respects the
coordinate-power projection. -/
theorem weightedProjective_finiteQuotient [Finite ι] (hw : ∀ i, 0 < w i) :
    ∃ e : Quotient (projectiveFiniteOrbit w) ≃ₜ weightedQuotient ι w,
      ∀ x, e (Quotient.mk _ x) = projectiveCoordinatePower w x := by
  sorry

/-- In positive projective dimension, well formed means that the gcd
of the n weights left after omitting any one of n+1 coordinates is one. -/
def WellFormedWeights {n : ℕ} (v : Fin (n+1) → ℕ) : Prop :=
  n = 0 ∨ ∀ j : Fin (n+1), (Finset.univ.erase j).gcd v = 1

/-- Normalization preserves the weighted quotient. The map is a
coordinate power map of a common weighted degree. The printed
`(n−2)`-tuple is replaced by the gcd of the n remaining weights. -/
theorem weightedProjective_wellFormedReduction {n : ℕ}
    (v : Fin (n+1) → ℕ) (hv : ∀ j, 0 < v j) :
    ∃ (v' r : Fin (n+1) → ℕ) (d : ℕ),
      (∀ j, 0 < v' j) ∧ WellFormedWeights v' ∧ (∀ j, 0 < r j) ∧ 0 < d ∧
      (∀ j, r j * v j = d * v' j) ∧
      ∃ e : weightedQuotient (Fin (n+1)) v ≃ₜ weightedQuotient (Fin (n+1)) v',
        ∀ x : PuncturedCoordinates (Fin (n+1)),
          e (Quotient.mk _ x) = Quotient.mk _ (puncturedPower r x) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
