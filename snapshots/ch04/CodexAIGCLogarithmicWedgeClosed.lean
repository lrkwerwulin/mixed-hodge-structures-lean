import CodexAIGCLogarithmicExteriorDerivative
import CodexAIGCLogarithmicWedgeDeterminant
import CodexAIGCKoszulDlogClosed

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace Filter
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.LogarithmicExteriorDerivative

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)

private theorem cast_zero {m n : ℕ} (h : m = n) :
    cast (congrArg (LogarithmicForm D V) h) (0 : LogarithmicForm D V m) = 0 := by
  subst n
  rfl

private theorem derivative_cast {m n : ℕ} (h : m = n) (a : LogarithmicForm D V m) :
    logFormDerivative D V n (cast (congrArg (LogarithmicForm D V) h) a) =
      cast (congrArg (fun k => LogarithmicForm D V (k+1)) h) (logFormDerivative D V m a) := by
  subst n
  rfl

private theorem wedge_zero_left {p q : ℕ} (a : LogarithmicForm D V q) :
    logarithmicWedge D V (0 : LogarithmicForm D V p) a = 0 := by
  change LogarithmicWedgeMap.bilinear D V p q 0 a = 0
  rw [map_zero, LinearMap.zero_apply]

private theorem wedge_zero_right {p q : ℕ} (a : LogarithmicForm D V p) :
    logarithmicWedge D V a (0 : LogarithmicForm D V q) = 0 := by
  exact (LogarithmicWedgeMap.bilinear D V p q a).map_zero

private theorem one_closed :
    logFormDerivative D V 0 (ordinaryToLogSections D V 0 (holomorphicConstantForm X V 1)) = 0 := by
  classical
  let c := ordinaryToLogSections D V 0 (holomorphicConstantForm X V 1)
  let L := logFormDerivative D V 0 c
  let A : Alt X 0 := ContinuousAlternatingMap.constOfIsEmpty ℂ (Coordinates X) (Fin 0) 1
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  change L.val.val e z = 0
  by_cases hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e
  · have hEq : c.val.val e =ᶠ[𝓝 z] (fun _ => A) := by
      filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz] with w hw
      have hwV : w ∈ chartDomain X V e := ⟨hw.1, interior_mono Set.inter_subset_left hw.2⟩
      ext v
      change (if w ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e then
        (holomorphicConstantForm X V 1).val e w else 0) v = 1
      change w ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e at hw
      rw [if_pos hw]
      exact (Classical.choose_spec (exists_holomorphicConstantForm X V 1)).1 e w hwV v
    change (logFormDerivative D V 0 c).val.val e z = 0
    rw [derivative_at D V c e z hz, hEq.extDeriv_eq]
    ext v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · exact L.val.property.1.1 e z hz

theorem many_succ (q : ℕ) (a : Fin (q+1) → LogarithmicForm D V 1) :
    logarithmicWedgeMany D V (q+1) a =
      cast (congrArg (LogarithmicForm D V) (Nat.add_comm 1 q))
        (logarithmicWedge D V (a 0) (logarithmicWedgeMany D V q (fun i => a i.succ))) := rfl

/-- Wedges of the closed one-forms occurring in the original comparison are closed. -/
theorem many_closed (q : ℕ) (a : Fin q → LogarithmicForm D V 1)
    (ha : ∀ i, logFormDerivative D V 1 (a i) = 0) :
    logFormDerivative D V q (logarithmicWedgeMany D V q a) = 0 := by
  induction q with
  | zero => exact one_closed D V
  | succ q ih =>
    have hb := ih (fun i => a i.succ) (fun i => ha i.succ)
    rw [many_succ D V, derivative_cast D V (Nat.add_comm 1 q), wedge D V, ha 0, hb,
      wedge_zero_left D V, wedge_zero_right D V, cast_zero D V (WedgeBlockIndices.leftDegree 1 q), smul_zero, add_zero]
    exact cast_zero D V (congrArg (fun n : ℕ => n+1) (Nat.add_comm 1 q))

end CodexAIGC.LogarithmicExteriorDerivative

#print axioms CodexAIGC.LogarithmicExteriorDerivative.many_closed