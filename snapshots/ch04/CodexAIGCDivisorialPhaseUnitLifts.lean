import CodexAIGCDivisorialPhaseSections
import CodexAIGCContinuousCircleQuotient

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.DivisorialPhaseUnitLifts

open CategoryTheory TopologicalSpace Opposite
  MixedHodge.PetersSteenbrink.Ch04 DivisorialPhaseSections

local notation "𝕋" => AddCircle (1 : ℝ)

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem nonzero {V : Opens X.space} (m : (HolomorphicFunction X V)ˣ) (y : V) :
    m.val.val y ≠ 0 := by
  intro hn
  have h := congrArg (fun f : HolomorphicFunction X V => f.val y) m.val_inv
  change m.val.val y * m.inv.val y = (1 : ℂ) at h
  rw [hn, zero_mul] at h
  exact zero_ne_one h

/-- A unit defined across the actual divisor gives a phase with a real lift
on a neighborhood of every base point, including points of that divisor. -/
theorem locally_lift {V : Opens X.space} (m : (HolomorphicFunction X V)ˣ)
    (x : X.space) (hx : x ∈ V) :
    ∃ (W : Opens X.space) (h : W ≤ V), x ∈ W ∧ ∃ g : C(over D W, ℝ),
      ∀ y : over D W, (g y : 𝕋) =
        phaseSection D V ((divisorialUnitsInclusion D).hom.app (op V) m) ⟨y.val, h y.property⟩ := by
  let f : V → {z : ℂ // z ≠ 0} := fun y => ⟨m.val.val y, nonzero m y⟩
  have hf : Continuous f := (PeriodicHolomorphicConstants.continuous m.val).subtype_mk _
  let t : C(V, 𝕋) := ⟨fun y => ComplexContinuousPhase.phase (f y).val (f y).property,
    ComplexContinuousPhase.continuous_phase.comp hf⟩
  obtain ⟨W, h, hxW, b, hb⟩ := ContinuousCircleQuotient.locally_lift V t x hx
  let j : C(over D W, W) := ⟨fun y => ⟨D.inclusion y.val, y.property⟩,
    (D.inclusion.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨W, h, hxW, b.comp j, fun y => ?_⟩
  exact hb (j y)

#print axioms locally_lift

end CodexAIGC.DivisorialPhaseUnitLifts
