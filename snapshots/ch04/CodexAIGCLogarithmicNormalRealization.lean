import CodexAIGCLogarithmicTopWeightSplit
import CodexAIGCHolomorphicChartRealization
import CodexAIGCLogarithmicExpressionSum

noncomputable section
set_option autoImplicit false
open scoped Topology BigOperators
open Filter

namespace CodexAIGC.LogarithmicNormalRealization

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04
  LogarithmicMonomialRealization LogarithmicFactorDerivative
  LogarithmicTopWeightSplit AlternatingCoordinateWedgeCoefficient

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x)

private theorem evaluate_append {q : ℕ} {W : Opens X.space}
    (b : HolomorphicForm X W q) (a : Coordinates X → Alt X q) (z : Coordinates X)
    (ha : b.val c.chart z = a z) :
    ∀ (m : ℕ) (K : Fin m → Fin c.branches),
      (appendLogs (LocalLogExpression.ordinary q b) m K).evaluate z =
        append a m (fun i => Fin.castLE c.branches_le (K i)) z := by
  intro m
  induction m with
  | zero => intro K; exact ha
  | succ m ih =>
    intro K
    let j := Fin.castLE c.branches_le (K (Fin.last m))
    have hd : dlogCoordinate X j z = covector j z := by
      ext v
      rfl
    change localWedge X ((appendLogs (LocalLogExpression.ordinary q b) m (Fin.init K)).evaluate z)
        (dlogCoordinate X j z) =
      ComplexAlternatingWedge.wedge
        (append a m (fun i => Fin.castLE c.branches_le (Fin.init K i)) z) (covector j z)
    rw [HolomorphicChartOperations.wedge_eq, ih (Fin.init K), hd]

private theorem evaluate_weight_cast {q m n : ℕ} {W : Opens X.space} (h : m = n)
    (a : LocalLogExpression c W q m) (z : Coordinates X) :
    (cast (congrArg (LocalLogExpression c W q) h) a).evaluate z = a.evaluate z := by
  cases h
  rfl

/-- A finite analytic family on the normal faces gives a genuine local
logarithmic expression, with the same ordered normal wedge evaluations. -/
theorem locally {q m : ℕ} (V : Opens X.space) (hx : x ∈ V)
    (a : ↥(faces c m) → Coordinates X → Alt X q)
    (ha : ∀ i, AnalyticAt ℂ (a i) (c.chart.val x)) :
    ∃ W : Opens X.space, W ≤ V ∧ x ∈ W ∧
      ∃ e : LocalLogExpression c W (q+m) m, ∀ z ∈ chartDomain X W c.chart,
        e.evaluate z = LogarithmicNormalExpansion.sum (normals c (m := m)) a z := by
  let z₀ := c.chart.val x
  have hA : ∀ᶠ z in 𝓝 z₀, ∀ i, AnalyticAt ℂ (a i) z :=
    Filter.eventually_all.2 (fun i => (ha i).eventually_analyticAt)
  obtain ⟨O,hO,ho,hxO⟩ := eventually_nhds_iff.1 hA
  let f := c.chart.val
  let W : Opens X.space := V ⊓ ⟨f.source ∩ f ⁻¹' O, f.isOpen_inter_preimage ho⟩
  have hW : (W : Set X.space) ⊆ f.source := fun _ hy => hy.2.1
  have hdomain (z : Coordinates X) (hz : z ∈ chartDomain X W c.chart) : z ∈ O := by
    have hm : f.symm z ∈ W := interior_subset hz.2
    have hp := hm.2.2
    change f (f.symm z) ∈ O at hp
    rwa [f.right_inv hz.1] at hp
  refine ⟨W,inf_le_left,⟨hx,c.contains,hxO⟩,?_⟩
  apply LogarithmicExpressionSum.finiteSum (Finset.univ : Finset ↥(faces c m))
  intro i _
  have hb (r : Fin m) : (normals c i r).val < c.branches := by
    have h : normals c i r ∈ coordinateSet (normals c i) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ r)
    rw [coordinateSet_normals] at h
    exact (Finset.mem_filter.1 (face_subset c i h)).2
  let K (r : Fin m) : Fin c.branches := ⟨(normals c i r).val,hb r⟩
  have hK : (fun r => Fin.castLE c.branches_le (K r)) = normals c i :=
    funext (fun _ => Fin.ext rfl)
  have hAi : AnalyticOnNhd ℂ (a i) (chartDomain X W c.chart) := fun z hz => hO z (hdomain z hz) i
  let b := HolomorphicChartRealization.form c.chart hW (a i) hAi
  let e := appendLogs (LocalLogExpression.ordinary q b) m K
  refine ⟨cast (congrArg (LocalLogExpression c W (q+m)) (Nat.zero_add m)) e,fun z hz => ?_⟩
  rw [evaluate_weight_cast c (Nat.zero_add m) e z]
  have hv := HolomorphicChartRealization.value c.chart hW (a i) hAi z hz
  rw [evaluate_append c b (a i) z hv, hK]

#print axioms locally

end CodexAIGC.LogarithmicNormalRealization
