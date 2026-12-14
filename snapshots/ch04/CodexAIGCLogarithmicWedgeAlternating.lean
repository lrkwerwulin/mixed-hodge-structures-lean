import CodexAIGCLogarithmicWedgeDeterminant

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace Function
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.LogarithmicWedgeMap

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)

private theorem eq_of_eval {n : ℕ} {a b : LogarithmicForm D V n}
    (h : ∀ (e : Chart X) (z : Coordinates X),
      z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e →
      ∀ v, a.val.val e z v = b.val.val e z v) : a = b := by
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  ext v
  by_cases hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e
  · exact h e z hz v
  · rw [a.val.property.1.1 e z hz, b.val.property.1.1 e z hz]

private def row {n : ℕ} (e : Chart X) (z : Coordinates X) (v : Fin n → Coordinates X) :
    LogarithmicForm D V 1 →ₗ[ℂ] (Fin n → ℂ) where
  toFun a j := a.val.val e z (fun _ => v j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def atPoint {n : ℕ} (e : Chart X) (z : Coordinates X) (v : Fin n → Coordinates X) :
    LogarithmicForm D V 1 [⋀^Fin n]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating.compLinearMap (row D V e z v)

private theorem many_eval {n : ℕ} (a : Fin n → LogarithmicForm D V 1)
    (e : Chart X) (z : Coordinates X) (hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e)
    (v : Fin n → Coordinates X) :
    (logarithmicWedgeMany D V n a).val.val e z v = atPoint D V e z v a :=
  many_apply D V n a e z hz v

/-- The exact sectionwise wedge from the original Koszul formula is alternating. -/
def manyAlternating (n : ℕ) : LogarithmicForm D V 1 [⋀^Fin n]→ₗ[ℂ] LogarithmicForm D V n where
  toFun := logarithmicWedgeMany D V n
  map_update_add' := by
    intro _ a i b c
    apply eq_of_eval D V
    intro e z hz v
    change (logarithmicWedgeMany D V n (update a i (b+c))).val.val e z v =
      (logarithmicWedgeMany D V n (update a i b)).val.val e z v +
      (logarithmicWedgeMany D V n (update a i c)).val.val e z v
    simp only [many_eval D V _ e z hz v]
    exact (atPoint D V e z v).map_update_add a i b c
  map_update_smul' := by
    intro _ a i r b
    apply eq_of_eval D V
    intro e z hz v
    change (logarithmicWedgeMany D V n (update a i (r • b))).val.val e z v =
      r • (logarithmicWedgeMany D V n (update a i b)).val.val e z v
    simp only [many_eval D V _ e z hz v]
    exact (atPoint D V e z v).map_update_smul a i r b
  map_eq_zero_of_eq' := by
    intro a i j h hij
    apply eq_of_eval D V
    intro e z hz v
    change (logarithmicWedgeMany D V n a).val.val e z v = 0
    rw [many_eval D V _ e z hz v]
    exact (atPoint D V e z v).map_eq_zero_of_eq a h hij

@[simp] theorem manyAlternating_apply (n : ℕ) (a : Fin n → LogarithmicForm D V 1) :
    manyAlternating D V n a = logarithmicWedgeMany D V n a := rfl

end CodexAIGC.LogarithmicWedgeMap

#print axioms CodexAIGC.LogarithmicWedgeMap.manyAlternating