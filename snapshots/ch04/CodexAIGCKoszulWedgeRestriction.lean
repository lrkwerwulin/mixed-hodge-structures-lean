import CodexAIGCLogarithmicWedgeDeterminant
import CodexAIGCHolomorphicRestrictionIdentities

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KoszulPhiSections

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
variable {V W : Opens X.space} (h : W ≤ V)

/-- Restricting an original logarithmic form commutes with multiplying by a coefficient. -/
theorem coefficient_restrict (n : ℕ) (f : HolomorphicFunction X V) (a : LogarithmicForm D V n) :
    logFormRestrict D h n (logCoefficientMultiply D V n f a) =
      logCoefficientMultiply D W n (functionRestrict X h f) (logFormRestrict D h n a) := by
  let hv : V ⊓ D.openComplement ≤ V := inf_le_left
  let hw : W ⊓ D.openComplement ≤ W := inf_le_left
  let hp : W ⊓ D.openComplement ≤ V ⊓ D.openComplement := inf_le_inf_right _ h
  apply Subtype.ext
  change formRestrict X hp n (coefficientFormMultiply X (V ⊓ D.openComplement) n
      (functionRestrict X hv f) a.val) =
    coefficientFormMultiply X (W ⊓ D.openComplement) n
      (functionRestrict X hw (functionRestrict X h f)) (formRestrict X hp n a.val)
  rw [HolomorphicRestrictionIdentities.coefficient_restrict X hp]
  rfl

/-- The iterated wedge in the original comparison commutes with open restriction. -/
theorem wedgeMany_restrict (n : ℕ) (a : Fin n → LogarithmicForm D V 1) :
    logFormRestrict D h n (logarithmicWedgeMany D V n a) =
      logarithmicWedgeMany D W n (fun i => logFormRestrict D h 1 (a i)) := by
  classical
  let hp : W ⊓ D.openComplement ≤ V ⊓ D.openComplement := inf_le_inf_right _ h
  let b := fun i => logFormRestrict D h 1 (a i)
  let l := logFormRestrict D h n (logarithmicWedgeMany D V n a)
  let r := logarithmicWedgeMany D W n b
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  change l.val.val e z = r.val.val e z
  ext v
  by_cases hz : z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) e
  · have hzV : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e :=
      ⟨hz.1, interior_mono hp hz.2⟩
    have restrict_at (p : ℕ) (c : LogarithmicForm D V p) (w : Fin p → Coordinates X) :
        (logFormRestrict D h p c).val.val e z w = c.val.val e z w := by
      change (if z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) e then
        c.val.val e z else 0) w = _
      rw [if_pos hz]
    change (logFormRestrict D h n (logarithmicWedgeMany D V n a)).val.val e z v =
      (logarithmicWedgeMany D W n b).val.val e z v
    rw [restrict_at, LogarithmicWedgeMap.many_apply D V n a e z hzV v,
      LogarithmicWedgeMap.many_apply D W n b e z hz v]
    apply congrArg Matrix.det
    ext i j
    exact (restrict_at 1 (a i) _).symm
  · rw [l.val.property.1.1 e z hz, r.val.property.1.1 e z hz]

end CodexAIGC.KoszulPhiSections

#print axioms CodexAIGC.KoszulPhiSections.coefficient_restrict
#print axioms CodexAIGC.KoszulPhiSections.wedgeMany_restrict