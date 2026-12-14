import CodexAIGCLogarithmicWedgeMap
import CodexAIGCWedgeDeterminant
import CodexAIGCKoszulConstructionBase

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.LogarithmicWedgeMap

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
variable (V : Opens X.space)

private theorem cast_apply {m n : ℕ} (h : m = n)
    (a : LogarithmicForm D V m) (e : Chart X) (z : Coordinates X)
    (v : Fin n → Coordinates X) :
    (cast (congrArg (LogarithmicForm D V) h) a).val.val e z v =
      a.val.val e z (fun i => v (i.cast h)) := by
  subst n
  rfl

private theorem many_succ (n : ℕ) (a : Fin (n+1) → LogarithmicForm D V 1) :
    logarithmicWedgeMany D V (n+1) a =
      cast (congrArg (LogarithmicForm D V) (Nat.add_comm 1 n))
        (logarithmicWedge D V (a 0) (logarithmicWedgeMany D V n (fun i => a i.succ))) := by
  rfl

/-- The sectionwise wedge of one-forms used in the Koszul map is given by the determinant
of their evaluations on the vector arguments. -/
theorem many_apply (n : ℕ) (a : Fin n → LogarithmicForm D V 1)
    (e : Chart X) (z : Coordinates X) (hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e)
    (v : Fin n → Coordinates X) :
    (logarithmicWedgeMany D V n a).val.val e z v =
      Matrix.det (Matrix.of (fun i j => (a i).val.val e z (fun _ => v j))) := by
  classical
  induction n with
  | zero =>
    have hzV : z ∈ chartDomain X V e := ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
    rw [Matrix.det_fin_zero]
    change (if z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e then
      (holomorphicConstantForm X V 1).val e z else 0) v = 1
    rw [if_pos hz]
    exact (Classical.choose_spec (exists_holomorphicConstantForm X V 1)).1 e z hzV v
  | succ n ih =>
    rw [many_succ, cast_apply D V (Nat.add_comm 1 n), coordinate,
      WedgeDeterminant.wedge_one, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    rfl

end CodexAIGC.LogarithmicWedgeMap

#print axioms CodexAIGC.LogarithmicWedgeMap.many_apply