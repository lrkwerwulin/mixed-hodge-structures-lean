import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace CodexAIGC.ComplexUltrafilter

variable {I : Type*} (u : Ultrafilter I)

abbrev GermField := Filter.Germ (u : Filter I) ℂ

private theorem tendsto_add {x y : GermField u} {a b : ℂ}
    (hx : x.Tendsto (𝓝 a)) (hy : y.Tendsto (𝓝 b)) :
    (x + y).Tendsto (𝓝 (a + b)) := by
  induction x, y using Germ.inductionOn₂
  exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp hx).add (Germ.coe_tendsto.mp hy))

private theorem tendsto_mul {x y : GermField u} {a b : ℂ}
    (hx : x.Tendsto (𝓝 a)) (hy : y.Tendsto (𝓝 b)) :
    (x * y).Tendsto (𝓝 (a * b)) := by
  induction x, y using Germ.inductionOn₂
  exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp hx).mul (Germ.coe_tendsto.mp hy))

private theorem tendsto_neg {x : GermField u} {a : ℂ} (hx : x.Tendsto (𝓝 a)) :
    (-x).Tendsto (𝓝 (-a)) := by
  induction x using Germ.inductionOn
  exact Germ.coe_tendsto.mpr (Germ.coe_tendsto.mp hx).neg

private def convergentSubring : Subring (GermField u) where
  carrier := {x | ∃ z : ℂ, x.Tendsto (𝓝 z)}
  zero_mem' := ⟨0, Germ.coe_tendsto.mpr tendsto_const_nhds⟩
  one_mem' := ⟨1, Germ.coe_tendsto.mpr tendsto_const_nhds⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, tendsto_add u ha hb⟩
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, tendsto_mul u ha hb⟩
  neg_mem' := fun ⟨a, ha⟩ => ⟨-a, tendsto_neg u ha⟩

private theorem exists_tendsto_of_eventually_norm_le {f : I → ℂ} {r : ℝ}
    (h : ∀ᶠ i in (u : Filter I), ‖f i‖ ≤ r) :
    ∃ z : ℂ, Tendsto f (u : Filter I) (𝓝 z) := by
  have hmem : Metric.closedBall (0 : ℂ) r ∈ u.map f :=
    Ultrafilter.mem_map.mpr (h.mono fun _ hi => Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hi))
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) r).ultrafilter_le_nhds' (u.map f) hmem
  refine ⟨z, ?_⟩
  change Filter.map f (u : Filter I) ≤ 𝓝 z
  simpa only [Ultrafilter.coe_map] using hz

/-- The valuation ring of complex germs with a finite limit along the ultrafilter. -/
def limitRing : ValuationSubring (GermField u) :=
  ValuationSubring.ofSubring (convergentSubring u) (by
    intro x
    induction x using Germ.inductionOn with
    | _ f =>
      rcases Ultrafilter.eventually_or.mp (Eventually.of_forall
        (fun i => le_or_gt ‖f i‖ (1 : ℝ)) :
          ∀ᶠ i in (u : Filter I), ‖f i‖ ≤ 1 ∨ 1 < ‖f i‖) with hf | hf
      · obtain ⟨z, hz⟩ := exists_tendsto_of_eventually_norm_le u hf
        exact Or.inl ⟨z, Germ.coe_tendsto.mpr hz⟩
      · have hinv : ∀ᶠ i in (u : Filter I), ‖(f i)⁻¹‖ ≤ 1 :=
          hf.mono (fun i hi => by rw [norm_inv]; exact inv_le_one_of_one_le₀ hi.le)
        obtain ⟨z, hz⟩ := exists_tendsto_of_eventually_norm_le u hinv
        exact Or.inr ⟨z, Germ.coe_tendsto.mpr hz⟩)

/-- A complex family with a specified limit represents an element of the valuation ring. -/
theorem germ_mem_limitRing {f : I → ℂ} {z : ℂ} (h : Tendsto f (u : Filter I) (𝓝 z)) :
    (f : GermField u) ∈ limitRing u :=
  ⟨z, Germ.coe_tendsto.mpr h⟩

private theorem tendsto_unique {x : GermField u} {a b : ℂ}
    (ha : x.Tendsto (𝓝 a)) (hb : x.Tendsto (𝓝 b)) : a = b := by
  induction x using Germ.inductionOn
  exact tendsto_nhds_unique (Germ.coe_tendsto.mp ha) (Germ.coe_tendsto.mp hb)

private theorem limit_exists (x : limitRing u) : ∃ z : ℂ, (x : GermField u).Tendsto (𝓝 z) :=
  x.property

private def limitValue (x : limitRing u) : ℂ := Classical.choose (limit_exists u x)

private theorem tendsto_limitValue (x : limitRing u) :
    (x : GermField u).Tendsto (𝓝 (limitValue u x)) :=
  Classical.choose_spec (limit_exists u x)

/-- The ring homomorphism taking a convergent ultrafilter germ to its unique limit. -/
def standardPart : limitRing u →+* ℂ where
  toFun := limitValue u
  map_one' := tendsto_unique u (tendsto_limitValue u 1) (Germ.coe_tendsto.mpr tendsto_const_nhds)
  map_zero' := tendsto_unique u (tendsto_limitValue u 0) (Germ.coe_tendsto.mpr tendsto_const_nhds)
  map_mul' x y := tendsto_unique u (tendsto_limitValue u (x * y))
    (tendsto_mul u (tendsto_limitValue u x) (tendsto_limitValue u y))
  map_add' x y := tendsto_unique u (tendsto_limitValue u (x + y))
    (tendsto_add u (tendsto_limitValue u x) (tendsto_limitValue u y))

theorem germ_tendsto_standardPart (x : limitRing u) :
    (x : GermField u).Tendsto (𝓝 (standardPart u x)) :=
  tendsto_limitValue u x

theorem standardPart_eq {x : limitRing u} {z : ℂ} (h : (x : GermField u).Tendsto (𝓝 z)) :
    standardPart u x = z :=
  tendsto_unique u (germ_tendsto_standardPart u x) h

/-- Complex scalars enter the valuation ring as constant germs. -/
def constant : ℂ →+* limitRing u where
  toFun z := ⟨Germ.const z, germ_mem_limitRing u tendsto_const_nhds⟩
  map_one' := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

@[simp]
theorem standardPart_constant (z : ℂ) : standardPart u (constant u z) = z :=
  standardPart_eq u (Germ.coe_tendsto.mpr tendsto_const_nhds)

#print axioms limitRing
#print axioms standardPart
#print axioms standardPart_constant

end CodexAIGC.ComplexUltrafilter
