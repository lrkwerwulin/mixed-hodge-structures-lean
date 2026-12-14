import CodexAIGCLogarithmicDiagonalConstants
import CodexAIGCLogarithmicLocalWeightPrimitive

noncomputable section
set_option autoImplicit false
open scoped Topology BigOperators
open Filter

namespace CodexAIGC.LogarithmicDiagonalExpression

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04
  AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
  LogarithmicWeightChartExpansion LogarithmicCoordinateWeight
  LogarithmicTopWeightSplit LogarithmicCorrectionCalculus
  LogarithmicLocalWeightPrimitive

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {x : X.space}
  (c : AdaptedChart D.component x)

/- The following derivative bookkeeping is copied from the checked CP255
   local primitive construction, now used in complementary degree zero. -/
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

/-- A diagonal logarithmic cycle has a local expression as a lower-weight
form plus the constant normal sum on all faces through the center. The
coefficients are actual zero-forms at that center. -/
theorem exists_constants {m : ℕ} (V : Opens X.space) (hxV : x ∈ V)
    (e : LocalLogExpression c V (0+(m+1)) (m+1))
    (hDiff : ∀ {p : ℕ} {W : Opens X.space} (b : LocalLogExpression c W p m),
      ∀ z ∈ chartDomain X W c.chart, offBranches c z → DifferentiableAt ℂ b.evaluate z)
    (hLowerD : ∀ {p : ℕ} {W : Opens X.space} (_ : x ∈ W) (b : LocalLogExpression c W p m),
      ∀ v : Fin (p+1) → Coordinates X,
        Expansion (branches c) m (c.chart.val x) (fun z => extDeriv b.evaluate z v))
    (he : ∀ v : Fin ((0+(m+1))+1) → Coordinates X,
      Expansion (branches c) m (c.chart.val x) (fun z => extDeriv e.evaluate z v)) :
    ∃ (U : Opens X.space), U ≤ V ∧ x ∈ U ∧
      ∃ (l : LocalLogExpression c U (0+(m+1)) m)
        (k : ↥(faces c (m+1)) → Alt X 0),
        (∀ i, ¬ LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) i → k i = 0) ∧
        ∀ z ∈ chartDomain X U c.chart, offBranches c z →
          e.evaluate z = l.evaluate z +
            LogarithmicNormalExpansion.sum (normals c) (fun i _ => k i) z := by
  classical
  obtain ⟨W,hW,hxW,l₀,a,ha,hE⟩ :=
    LogarithmicLocalTopDecomposition.decompose c 0 m V hxV e
  let N := normals c (m := m+1)
  let k := LogarithmicDiagonalConstants.coefficient N (c.chart.val x) a
  let r i (z : Coordinates X) := a i z - k i
  let residue (z : Coordinates X) := l₀.evaluate z + LogarithmicNormalExpansion.sum N r z
  have hClosed := derivative_of_top c hxW e.evaluate l₀ a ha hE
    (hDiff l₀) he (hLowerD hxW l₀)
  have hR (J : SortedIndex X.dimension (0+(m+1))) :
      Expansion (tupleBranches c J.val) m (c.chart.val x)
        (fun z => residue z (coordinateTuple J.val)) := by
    have hn := LogarithmicDiagonalConstants.reduction N (normals_injective c)
      (normals_distinct c) a (branches c) (branch_normals c) ha hClosed
      J.val J.property.injective
    rw [restrict_denominator c J.val] at hn
    simpa only [residue, ContinuousAlternatingMap.add_apply] using
      (normalized _ (center_mem c hxW) l₀ J.val J.property.injective).add hn
  obtain ⟨U,hU,hxU,l,hl⟩ := LogarithmicChartReassembly.exists_expression W hxW residue hR
  refine ⟨U,hU.trans hW,hxU,l,k,?_,?_⟩
  · intro i hi
    dsimp only [k, LogarithmicDiagonalConstants.coefficient]
    rw [if_neg hi]
  · intro z hz hn
    have hzW := domain_mono c hU hz
    have hn' (i : Fin c.branches) : z (Fin.castLE c.branches_le i) ≠ 0 :=
      hn _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,i.isLt⟩)
    have hl' := hl z hz hn'
    have hs := normal_sub N a (fun i _ => k i) z
    change LogarithmicNormalExpansion.sum N r z =
      LogarithmicNormalExpansion.sum N a z -
        LogarithmicNormalExpansion.sum N (fun i _ => k i) z at hs
    rw [hE z hzW hn]
    change _ = l.evaluate z + LogarithmicNormalExpansion.sum N (fun i _ => k i) z
    rw [hl']
    change _ = (l₀.evaluate z + LogarithmicNormalExpansion.sum N r z) + _
    rw [hs]
    abel

/-- Equality modulo an original lower-weight expression determines every
constant coefficient on the active faces of the fixed adapted chart. -/
theorem eq_of_lower_expression {m : ℕ} (V : Opens X.space) (hxV : x ∈ V)
    (k l : ↥(faces c (m+1)) → Alt X 0)
    (hk : ∀ i, ¬ LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) i → k i = 0)
    (hl : ∀ i, ¬ LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) i → l i = 0)
    (e : LocalLogExpression c V (0+(m+1)) m)
    (he : ∀ z ∈ chartDomain X V c.chart, offBranches c z →
      LogarithmicNormalExpansion.sum (normals c) (fun i _ => k i) z -
        LogarithmicNormalExpansion.sum (normals c) (fun i _ => l i) z = e.evaluate z) :
    k = l := by
  apply LogarithmicDiagonalConstants.eq_of_difference_lower (normals c)
    (normals_injective c) (normals_distinct c) k l (branches c) (branch_normals c) hk hl
  intro v
  refine transfer (LogarithmicCommonDenominator.expression
    (c.chart.val x) (center_mem c hxV) e v) ?_
  filter_upwards [eventually_domain c (center_mem c hxV)] with z hz hn
  exact congrArg (fun f : Alt X (0+(m+1)) => f v) (he z hz hn).symm

end CodexAIGC.LogarithmicDiagonalExpression

#print axioms CodexAIGC.LogarithmicDiagonalExpression.exists_constants
#print axioms CodexAIGC.LogarithmicDiagonalExpression.eq_of_lower_expression
