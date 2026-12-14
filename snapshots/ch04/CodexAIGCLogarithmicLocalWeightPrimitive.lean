import CodexAIGCLogarithmicCorrectionCalculus
import CodexAIGCLogarithmicClosedNormalSum
import CodexAIGCLogarithmicLocalTopDecomposition
import CodexAIGCLogarithmicNormalRealization

noncomputable section
set_option autoImplicit false
open scoped Topology BigOperators
open Filter

namespace CodexAIGC.LogarithmicLocalWeightPrimitive

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04
  AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
  LogarithmicWeightChartExpansion LogarithmicCoordinateWeight
  LogarithmicTopWeightSplit LogarithmicCorrectionCalculus

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {x : X.space}
  (c : AdaptedChart D.component x)

def offBranches (z : Coordinates X) : Prop := ∀ i ∈ branches c, z i ≠ 0

private theorem eventually_off {z : Coordinates X} (hz : offBranches c z) :
    ∀ᶠ w in 𝓝 z, offBranches c w :=
  (Filter.eventually_all_finset _).2 (fun i hi =>
    ((ContinuousLinearMap.proj i : Coordinates X →L[ℂ] ℂ).continuous.continuousAt).eventually_ne (hz i hi))

private theorem eventually_domain {U : Opens X.space} {z : Coordinates X}
    (hz : z ∈ chartDomain X U c.chart) : ∀ᶠ w in 𝓝 z, w ∈ chartDomain X U c.chart :=
  (c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz

private theorem center_mem {U : Opens X.space} (hx : x ∈ U) :
    c.chart.val x ∈ chartDomain X U c.chart :=
  HolomorphicChartRealization.value_mem c.chart hx c.contains

private theorem domain_mono {U W : Opens X.space} (h : U ≤ W)
    {z : Coordinates X} (hz : z ∈ chartDomain X U c.chart) :
    z ∈ chartDomain X W c.chart := ⟨hz.1,interior_mono h hz.2⟩

private theorem branch_normals {m : ℕ} (i : ↥(faces c m)) :
    coordinateSet (normals c i) ⊆ branches c := by
  rw [coordinateSet_normals]
  exact face_subset c i

private theorem normal_ne {m : ℕ} {z : Coordinates X} (hz : offBranches c z)
    (i : ↥(faces c m)) (j : Fin m) : z (normals c i j) ≠ 0 :=
  hz _ (branch_normals c i (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

private theorem restrict_denominator {p : ℕ} (J : Fin p → Fin X.dimension) :
    branches c ∩ coordinateSet J = tupleBranches c J := by
  ext j
  simp only [branches, tupleBranches, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and, and_comm]

private theorem derivative_of_top {p m : ℕ} {W : Opens X.space} (hxW : x ∈ W)
    (e : Coordinates X → Alt X (p+(m+1)))
    (b : LocalLogExpression c W (p+(m+1)) m)
    (a : ↥(faces c (m+1)) → Coordinates X → Alt X p)
    (ha : ∀ i, AnalyticAt ℂ (a i) (c.chart.val x))
    (hE : ∀ z ∈ chartDomain X W c.chart, offBranches c z →
      e z = b.evaluate z + LogarithmicNormalExpansion.sum (normals c (m := m+1)) a z)
    (hDiff : ∀ z ∈ chartDomain X W c.chart, offBranches c z → DifferentiableAt ℂ b.evaluate z)
    (he : ∀ v : Fin ((p+(m+1))+1) → Coordinates X,
      Expansion (branches c) m (c.chart.val x) (fun z => extDeriv e z v))
    (hb : ∀ v : Fin ((p+(m+1))+1) → Coordinates X,
      Expansion (branches c) m (c.chart.val x) (fun z => extDeriv b.evaluate z v))
    (v : Fin ((p+(m+1))+1) → Coordinates X) :
    Expansion (branches c) m (c.chart.val x)
      (fun z => extDeriv (LogarithmicNormalExpansion.sum (normals c (m := m+1)) a) z v) := by
  let top := LogarithmicNormalExpansion.sum (normals c (m := m+1)) a
  refine transfer (subtract (he v) (hb v)) ?_
  have hA : ∀ᶠ z in 𝓝 (c.chart.val x), ∀ i, AnalyticAt ℂ (a i) z :=
    Filter.eventually_all.2 (fun i => (ha i).eventually_analyticAt)
  filter_upwards [eventually_domain c (center_mem c hxW), hA] with z hz hAz hzn
  have heq : e =ᶠ[𝓝 z] fun w => b.evaluate w + top w := by
    filter_upwards [eventually_domain c hz,eventually_off c hzn] with w hw hn
    exact hE w hw hn
  have hTop : AnalyticAt ℂ top z := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact LogarithmicFactorDerivative.analyticAt (hAz i) (m+1) (normals c i) (normal_ne c hzn i)
  have hD := heq.extDeriv_eq.trans (extDeriv_fun_add (hDiff z hz hzn) hTop.differentiableAt)
  rw [hD, ContinuousAlternatingMap.add_apply, add_sub_cancel_left]

/-- The original local logarithmic expression of degree above the weight
admits a primitive modulo lower weight wherever its derivative has lower
weight. The derivative bounds are expressed using the actual exterior
derivative in the chosen adapted chart. -/
theorem exists_correction {q m : ℕ} (V : Opens X.space) (hxV : x ∈ V)
    (e : LocalLogExpression c V ((q+1)+(m+1)) (m+1))
    (hDiff : ∀ {p : ℕ} {W : Opens X.space} (b : LocalLogExpression c W p m),
      ∀ z ∈ chartDomain X W c.chart, offBranches c z → DifferentiableAt ℂ b.evaluate z)
    (hLowerD : ∀ {p : ℕ} {W : Opens X.space} (_ : x ∈ W) (b : LocalLogExpression c W p m),
      ∀ v : Fin (p+1) → Coordinates X,
        Expansion (branches c) m (c.chart.val x) (fun z => extDeriv b.evaluate z v))
    (he : ∀ v : Fin (((q+1)+(m+1))+1) → Coordinates X,
      Expansion (branches c) m (c.chart.val x) (fun z => extDeriv e.evaluate z v)) :
    ∃ W U : Opens X.space, W ≤ V ∧ x ∈ U ∧ U ≤ W ∧
      ∃ (u : LocalLogExpression c W (q+(m+1)) (m+1))
        (l : LocalLogExpression c U ((q+1)+(m+1)) m),
        ∀ z ∈ chartDomain X U c.chart, offBranches c z →
          e.evaluate z -
            cast (congrArg (Alt X) (Nat.succ_add q (m+1)).symm) (extDeriv u.evaluate z) =
          l.evaluate z := by
  obtain ⟨W₀,hW₀,hxW₀,l₀,a,ha,hE⟩ :=
    LogarithmicLocalTopDecomposition.decompose c (q+1) m V hxV e
  let N := normals c (m := m+1)
  have hClosed := derivative_of_top c hxW₀ e.evaluate l₀ a ha hE
    (hDiff l₀) he (hLowerD hxW₀ l₀)
  obtain ⟨b,hb,hrA,hrFaces⟩ := LogarithmicClosedNormalSum.primitive_coefficients N
    (normals_injective c) (normals_distinct c) a (branches c) (branch_normals c) ha hClosed
  let r i (z : Coordinates X) := a i z - extDeriv (b i) z
  let residue (z : Coordinates X) := l₀.evaluate z + LogarithmicNormalExpansion.sum N r z
  have hR (J : SortedIndex X.dimension ((q+1)+(m+1))) :
      Expansion (tupleBranches c J.val) m (c.chart.val x)
        (fun z => residue z (coordinateTuple J.val)) := by
    have hn := LogarithmicNormalExpansion.lower_at_tuple N (normals_injective c)
      (normals_distinct c) r (branches c) (branch_normals c) hrA hrFaces J.val J.property.injective
    rw [restrict_denominator c J.val] at hn
    simpa only [residue,ContinuousAlternatingMap.add_apply] using
      (normalized _ (center_mem c hxW₀) l₀ J.val J.property.injective).add hn
  obtain ⟨W,hW,hxW,u,hu⟩ := LogarithmicNormalRealization.locally c W₀ hxW₀ b hb
  have hb' : ∀ᶠ z in 𝓝 (c.chart.val x), ∀ i, AnalyticAt ℂ (b i) z :=
    Filter.eventually_all.2 (fun i => (hb i).eventually_analyticAt)
  obtain ⟨O,hO,ho,hxO⟩ := eventually_nhds_iff.1 hb'
  let T : Opens X.space := W ⊓
    ⟨c.chart.val.source ∩ c.chart.val ⁻¹' O,c.chart.val.isOpen_inter_preimage ho⟩
  have hxT : x ∈ T := ⟨hxW,c.contains,hxO⟩
  have hT : T ≤ W := inf_le_left
  obtain ⟨U,hU,hxU,l,hl⟩ := LogarithmicChartReassembly.exists_expression T hxT residue hR
  refine ⟨W,U,hW.trans hW₀,hxU,hU.trans hT,u,l,fun z hz hn => ?_⟩
  have hzT := domain_mono c hU hz
  have hzW := domain_mono c hT hzT
  have hzW₀ := domain_mono c hW hzW
  have hzO : z ∈ O := by
    have hp := (show c.chart.val.symm z ∈ T from interior_subset hzT.2).2.2
    change c.chart.val (c.chart.val.symm z) ∈ O at hp
    rwa [c.chart.val.right_inv hzT.1] at hp
  have hu' : u.evaluate =ᶠ[𝓝 z] LogarithmicNormalExpansion.sum N b := by
    filter_upwards [eventually_domain c hzW] with w hw
    exact hu w hw
  let h : (q+1)+(m+1) = (q+(m+1))+1 := Nat.succ_add q (m+1)
  have hd := LogarithmicNormalDifferential.exterior_sum Finset.univ N b
    (fun i _ => hO z hzO i) (fun i _ => normal_ne c hn i)
  change cast (congrArg (Alt X) h) (LogarithmicNormalExpansion.sum N (fun i => extDeriv (b i)) z) =
    extDeriv (LogarithmicNormalExpansion.sum N b) z at hd
  have hp : cast (congrArg (Alt X) h.symm) (extDeriv u.evaluate z) =
      LogarithmicNormalExpansion.sum N (fun i => extDeriv (b i)) z := by
    rw [hu'.extDeriv_eq, ← hd]
    simp only [cast_cast, cast_eq]
  have hn' (i : Fin c.branches) : z (Fin.castLE c.branches_le i) ≠ 0 :=
    hn _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,i.isLt⟩)
  rw [hp,hE z hzW₀ hn,hl z hz hn']
  change _ = l₀.evaluate z + LogarithmicNormalExpansion.sum N r z
  rw [normal_sub N a (fun i => extDeriv (b i)) z, add_sub_assoc]

#print axioms exists_correction

end CodexAIGC.LogarithmicLocalWeightPrimitive
