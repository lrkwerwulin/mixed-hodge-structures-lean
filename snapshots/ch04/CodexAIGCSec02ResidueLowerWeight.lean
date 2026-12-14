import CodexAIGCWeightedLogDerivative
import CodexAIGCStacksLogLocalGenerationProbe
import Mathlib.Data.Finset.Preimage

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.Sec02ResidueLowerWeight

open ComplexAnalysis
open StacksLogLocalGenerationProbe (branches)

private def VanishesOnNormalVectors {X : AnalyticManifold} {p : ℕ}
    (T : Coordinates X →L[ℂ] Coordinates X) (m : ℕ) (a : Alt X p) : Prop :=
  ∀ (v : Fin p → Coordinates X) (s : Finset (Fin p)),
    m < s.card → (∀ i ∈ s, T (v i) = 0) → a v = 0

private theorem wedge_one {X : AnalyticManifold} {p m : ℕ}
    {T : Coordinates X →L[ℂ] Coordinates X} {a : Alt X p}
    (ha : VanishesOnNormalVectors T m a) (b : Alt X 1) :
    VanishesOnNormalVectors T (m + 1) (localWedge X a b) := by
  classical
  intro v s hs hz
  rw [localWedge_apply, wedgeValue]
  apply mul_eq_zero.mpr
  right
  apply Finset.sum_eq_zero
  intro σ _
  let f : Fin p → Fin (p + 1) := fun i => σ i.castSucc
  have hf : Function.Injective f := σ.injective.comp (Fin.castSucc_injective p)
  let last := σ (Fin.last p)
  let t := s.erase last
  let u := t.preimage f hf.injOn
  have hrange : ∀ i ∈ t, i ∈ Set.range f := by
    intro i hi
    have hlast : i ≠ last := (Finset.mem_erase.mp hi).1
    have h : σ.symm i ≠ Fin.last p := by
      intro hh
      apply hlast
      change i = σ (Fin.last p)
      rw [← hh, Equiv.apply_symm_apply]
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last h
    refine ⟨j, ?_⟩
    change σ j.castSucc = i
    rw [hj, Equiv.apply_symm_apply]
  have hu : u.card = t.card := by
    change (t.preimage f hf.injOn).card = t.card
    rw [Finset.card_preimage, Finset.filter_true_of_mem hrange]
  have ht : s.card ≤ t.card + 1 := by
    change s.card ≤ (s.erase last).card + 1
    by_cases hlast : last ∈ s
    · exact (Finset.card_erase_add_one hlast).ge
    · rw [Finset.erase_eq_of_notMem hlast]
      omega
  have hz' (i : Fin p) (hi : i ∈ u) : T (v (f i)) = 0 :=
    hz (f i) (Finset.mem_of_mem_erase (Finset.mem_preimage.mp hi))
  have hv := ha (v ∘ f) u (by omega) hz'
  change (Equiv.Perm.sign σ : ℤ) * a (v ∘ f) * _ = 0
  rw [hv, mul_zero, zero_mul]

/-- Evaluate the expression in logarithmic tangent coordinates. A regular
factor sees the diagonal scaling, whereas each displayed dlog factor becomes
the corresponding coordinate covector. -/
def normalizedExpression {X : AnalyticManifold}
    {D : SimpleNormalCrossingDivisor X} {x : X.space} {c : AdaptedChart D.component x} {V : Set X.space} :
    ∀ {p m : ℕ}, LocalLogExpression c V p m → Coordinates X → Alt X p
  | _, _, .ordinary _ a, z =>
      (a.val c.chart z).compContinuousLinearMap (logCoordinateScaling (branches c) z)
  | _, _, .add a b, z => normalizedExpression a z + normalizedExpression b z
  | _, _, .scale r a, z => r • normalizedExpression a z
  | _, _, .logFactor i a, z => localWedge X (normalizedExpression a z)
      (dlogCoordinate X (Fin.castLE c.branches_le i) (fun _ => 1))
  | _, _, .increase a, z => normalizedExpression a z

private theorem normalized_vanish {X : AnalyticManifold}
    {D : SimpleNormalCrossingDivisor X} {x : X.space} {c : AdaptedChart D.component x} {V : Set X.space}
    {p m : ℕ} (e : LocalLogExpression c V p m) (z : Coordinates X) :
    VanishesOnNormalVectors (logCoordinateScaling (branches c) z) m (normalizedExpression e z) := by
  induction e with
  | ordinary p a =>
    intro v s hs hz
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hs
    exact (a.val c.chart z).toAlternatingMap.map_coord_zero i (hz i hi)
  | add a b ihA ihB =>
    intro v s hs hz
    change normalizedExpression a z v + normalizedExpression b z v = 0
    rw [ihA v s hs hz, ihB v s hs hz, add_zero]
  | scale r a ih =>
    intro v s hs hz
    change r • normalizedExpression a z v = 0
    rw [ih v s hs hz, smul_zero]
  | logFactor i a ih =>
    exact wedge_one ih _
  | increase a ih =>
    intro v s hs hz
    exact ih v s (by omega) hz

/-- At most m logarithmic factors cannot give a nonzero value on a tuple
containing more than m vectors killed by the diagonal scaling. -/
theorem normalizedExpression_eq_zero {X : AnalyticManifold}
    {D : SimpleNormalCrossingDivisor X} {x : X.space} {c : AdaptedChart D.component x} {V : Set X.space}
    {p m : ℕ} (e : LocalLogExpression c V p m) (z : Coordinates X)
    (v : Fin p → Coordinates X) (s : Finset (Fin p))
    (hc : m < s.card) (hs : ∀ i ∈ s, logCoordinateScaling (branches c) z (v i) = 0) :
    normalizedExpression e z v = 0 :=
  normalized_vanish e z v s hc hs

#print axioms normalizedExpression_eq_zero

end CodexAIGC.Sec02ResidueLowerWeight

