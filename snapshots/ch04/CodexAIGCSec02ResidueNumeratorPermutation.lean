import CodexAIGCSec02ResidueLinearChart
import CodexAIGCSec02ResidueSimplePole
import CodexAIGCPermutedAdaptedChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology BigOperators

namespace CodexAIGC.Sec02ResidueNumeratorPermutation

open MixedHodge.PetersSteenbrink.Ch04 SimplePoleFixedChartProbe
open Sec02OrderedResidueSlice Sec02ResidueCoordinateContraction Sec02ResidueSimplePole
open Sec02PointwiseResidueLaw Sec02ResiduePointValue
open Sec02OrderedResidueBoundary (tailEquation equation_on_slice)

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x) (s : Equiv.Perm (Fin c.branches))

/-- Regard the permuted ambient chart as an ordered chart at a point of
an intersection in its source. -/
def ordered_chart {I : Finset (Fin D.count)} (y : intersectionSpace D I)
    (hy : y.val ∈ c.chart.val.source) (h : I.card ≤ c.branches)
    (hs : ∀ j : Fin I.card, c.label (s (Fin.castLE h j)) = orderedLabel I j) :
    IntersectionAdaptedChart D I y where
  adapted :=
    { chart := (PermutedAdaptedChart.chart c s).chart
      contains := by rw [PermutedAdaptedChart.source]; exact hy
      branches := c.branches
      branches_le := c.branches_le
      label := s.toEmbedding.trans c.label
      component_equation := (PermutedAdaptedChart.chart c s).component_equation }
  enough := h
  first_labels := hs

private abbrev changeCoordinates : Coordinates X ≃L[ℂ] Coordinates X :=
  LinearAnalyticChart.permutation (FiniteBranchPermutation.ambient c.branches_le s)

/-- The inverse change of a coordinate vector sends it to the corresponding
coordinate vector in the original adapted chart. -/
theorem inverse_normal (i : Fin c.branches) :
    (changeCoordinates c s).symm (Pi.single (Fin.castLE c.branches_le i) 1) =
      (Pi.single (Fin.castLE c.branches_le (s i)) 1 : Coordinates X) := by
  let P := FiniteBranchPermutation.ambient c.branches_le s
  let L := changeCoordinates c s
  let j := Fin.castLE c.branches_le i
  have hj : P j = Fin.castLE c.branches_le (s i) :=
    FiniteBranchPermutation.ambient_apply c.branches_le s i
  change L.symm (Pi.single j 1) = (Pi.single (Fin.castLE c.branches_le (s i)) 1 : Coordinates X)
  rw [← hj]
  apply L.injective
  rw [L.apply_symm_apply]
  funext k
  change (Pi.single j 1 : Coordinates X) k = (Pi.single (P j) 1 : Coordinates X) (P k)
  by_cases hk : k = j
  · subst k
    simp only [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (fun h => hk (P.injective h))]

private theorem equation_permute (z : Coordinates X) :
    localEquation (PermutedAdaptedChart.chart c s) (changeCoordinates c s z) =
      localEquation c z := by
  change (∏ i : Fin c.branches, changeCoordinates c s z (Fin.castLE c.branches_le i)) =
    ∏ i : Fin c.branches, z (Fin.castLE c.branches_le i)
  simp only [changeCoordinates, LinearAnalyticChart.permutation_apply,
    FiniteBranchPermutation.ambient_apply]
  exact Fintype.prod_equiv s _ _ (fun _ => rfl)

set_option maxHeartbeats 650000 in
/-- An analytic numerator for the original logarithmic section remains a
numerator for the same section after changing the order of the ambient
normal coordinates. -/
theorem transport_numerator {p : ℕ} {V : Opens X.space}
    (a : LogarithmicForm D V p) (y : X.space) (hyV : y ∈ V)
    (hy : y ∈ c.chart.val.source) {N : Coordinates X → Alt X p}
    (hN : AnalyticAt ℂ N (c.chart.val y))
    (heq : ∀ᶠ z in 𝓝 (c.chart.val y), localEquation c z ≠ 0 →
      N z = localEquation c z • a.val.val c.chart z) :
    let b := PermutedAdaptedChart.chart c s
    let N' := Sec02ResidueLinearChart.transport (changeCoordinates c s) N
    AnalyticAt ℂ N' (b.chart.val y) ∧
      ∀ᶠ z in 𝓝 (b.chart.val y), localEquation b z ≠ 0 →
        N' z = localEquation b z • a.val.val b.chart z := by
  let b := PermutedAdaptedChart.chart c s
  let L := changeCoordinates c s
  let N' := Sec02ResidueLinearChart.transport L N
  let z₀ := c.chart.val y
  change AnalyticAt ℂ N' (L z₀) ∧ ∀ᶠ z in 𝓝 (L z₀),
    localEquation b z ≠ 0 → N' z = localEquation b z • a.val.val b.chart z
  refine ⟨Sec02ResidueLinearChart.analytic_transport L hN, ?_⟩
  have hdom : z₀ ∈ chartDomain X V c.chart :=
    HolomorphicChartRealization.value_mem c.chart hyV hy
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ chartDomain X V c.chart :=
    (c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hdom
  have h (z : Coordinates X) (hd : z ∈ chartDomain X V c.chart)
      (hz : localEquation c z ≠ 0)
      (hn : N z = localEquation c z • a.val.val c.chart z) :
      N' (L z) = localEquation b (L z) • a.val.val b.chart (L z) := by
    let t := c.chart.val.symm z
    have ht : t ∈ interior ((V ⊓ D.openComplement : Opens X.space) : Set X.space) := by
      rw [(V ⊓ D.openComplement).isOpen.interior_eq]
      exact ⟨interior_subset hd.2, (equation_ne_iff D c z hd.1).mp hz⟩
    have hf := Sec02ResidueLinearChart.form_value c.chart L a.val t ht
      (c.chart.val.map_target hd.1)
    have hz' : c.chart.val t = z := c.chart.val.right_inv hd.1
    rw [hz'] at hf
    change N' (L z) = localEquation b (L z) •
      a.val.val (LinearAnalyticChart.chart c.chart L) (L z)
    rw [hf, equation_permute c s]
    change (N (L.symm (L z))).compContinuousLinearMap L.symm.toContinuousLinearMap = _
    rw [L.symm_apply_apply, hn] <;> rfl
  have hAll : ∀ᶠ z in 𝓝 z₀, localEquation c z ≠ 0 →
      N' (L z) = localEquation b (L z) • a.val.val b.chart (L z) := by
    filter_upwards [hnear, heq] with z hd hn hz
    exact h z hd hz (hn hz)
  have hL : Tendsto (fun w : Coordinates X => L.symm w) (𝓝 (L z₀)) (𝓝 z₀) := by
    simpa only [L.symm_apply_apply] using (L.symm.continuous.continuousAt (x := L z₀)).tendsto
  have hAlong := hL.eventually hAll
  change ∀ᶠ w in 𝓝 (L z₀), localEquation c (L.symm w) ≠ 0 →
    N' (L (L.symm w)) = localEquation b (L (L.symm w)) • a.val.val b.chart (L (L.symm w)) at hAlong
  filter_upwards [hAlong] with w hw hn
  have hz : localEquation c (L.symm w) ≠ 0 := by
    rw [← equation_permute c s]
    change localEquation b (L (L.symm w)) ≠ 0
    rwa [L.apply_symm_apply]
  simpa only [L.apply_symm_apply] using hw hz

set_option maxHeartbeats 780000 in
/-- A zero residue at a clean point forces the analytic numerator to
vanish on the ordered normals and the tangent tuple in the original
ambient coordinates. -/
theorem numerator_eval_eq_zero {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space}
    (a : LogarithmicForm D V (I.card + q))
    (t : (intersectionModel D I).analytic.space) (ht : t ∈ cleanOpen D I V)
    (hsrc : (intersectionModel D I).map t ∈ c.chart.val.source)
    (h : I.card ≤ c.branches)
    (hlabels : ∀ j : Fin I.card, c.label (s (Fin.castLE h j)) = orderedLabel I j)
    {N : Coordinates X → Alt X (I.card + q)}
    (hN : AnalyticAt ℂ N (c.chart.val ((intersectionModel D I).map t)))
    (heq : ∀ᶠ z in 𝓝 (c.chart.val ((intersectionModel D I).map t)),
      localEquation c z ≠ 0 → N z = localEquation c z • a.val.val c.chart z)
    (hzero : ∀ e : Chart (intersectionModel D I).analytic, t ∈ e.val.source → raw a e (e.val t) = 0)
    (v : Fin q → Coordinates X)
    (hv : ∀ i (j : Fin I.card), v i (Fin.castLE c.branches_le (s (Fin.castLE h j))) = 0) :
    N (c.chart.val ((intersectionModel D I).map t))
        (Fin.append (fun j : Fin I.card => Pi.single (Fin.castLE c.branches_le (s (Fin.castLE h j))) 1) v) = 0 := by
  let y := (intersectionModel D I).map t
  let z := c.chart.val y
  let b := ordered_chart c s ((intersectionModel D I).underlying t) hsrc h hlabels
  let L := changeCoordinates c s
  let N' := Sec02ResidueLinearChart.transport L N
  have hchart : t ∈ (chart b).val.source := (source_iff b t).mpr (by
    change y ∈ (PermutedAdaptedChart.chart c s).chart.val.source
    rw [PermutedAdaptedChart.source]
    exact hsrc)
  have hTransport := transport_numerator c s a y ht.1 hsrc hN heq
  have hb₁ : AnalyticAt ℂ N' (b.adapted.chart.val y) := hTransport.1
  have hb₂ : ∀ᶠ w in 𝓝 (b.adapted.chart.val y), localEquation b.adapted w ≠ 0 →
      N' w = localEquation b.adapted w • a.val.val b.adapted.chart w := hTransport.2
  have hb₀ : value a t ht.1 (clean_of_boundary_complement D I t ht.2) (chart b) = 0 :=
    (raw_value a ht (chart b) hchart).symm.trans (hzero (chart b) hchart)
  have hC := contract_numerator b a t ht hchart hb₁ hb₂
  let w (i : Fin q) := sliceCast D I (CoordinateSliceFrame.project (bound b) (L (v i)))
  have htangent (i : Fin q) (j : Fin I.card) : L (v i) (Fin.castLE (bound b) j) = 0 := by
    change L (v i) (Fin.castLE c.branches_le (Fin.castLE h j)) = 0
    simpa only [L, changeCoordinates, LinearAnalyticChart.permutation_apply,
      FiniteBranchPermutation.ambient_apply] using hv i j
  have hw (i : Fin q) : ambientEmbedding b (w i) = L (v i) := by
    change CoordinateSliceFrame.embed (bound b) ((sliceCast D I).symm
      (sliceCast D I (CoordinateSliceFrame.project (bound b) (L (v i))))) = L (v i)
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact CoordinateSliceFrame.embed_project _ _
      ((CoordinateSliceFrame.first_zero_iff _ _).mpr (htangent i))
  have hnormal (j : Fin I.card) : L.symm (normal b j) =
      (Pi.single (Fin.castLE c.branches_le (s (Fin.castLE h j))) 1 : Coordinates X) :=
    inverse_normal c s (Fin.castLE h j)
  have hEval := congrArg (fun A : Alt (intersectionModel D I).analytic q => A w) hC
  change N (L.symm (L z)) (fun i => L.symm (Fin.append (normal b)
    (fun j => ambientEmbedding b (w j)) i)) =
    tailEquation b (b.adapted.chart.val y) *
      value a t ht.1 (clean_of_boundary_complement D I t ht.2) (chart b) w at hEval
  rw [L.symm_apply_apply, hb₀,
    show (0 : Alt (intersectionModel D I).analytic q) w = 0 from rfl, mul_zero] at hEval
  have hargs : (fun i => L.symm (Fin.append (normal b) (fun j => ambientEmbedding b (w j)) i)) =
      Fin.append (fun j : Fin I.card => Pi.single (Fin.castLE c.branches_le (s (Fin.castLE h j))) 1) v := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left, hnormal]
    · intro j
      simp only [Fin.append_right, hw, L.symm_apply_apply]
  rw [hargs] at hEval
  exact hEval

set_option maxHeartbeats 780000 in
/-- Vanishing of the numerator itself on a clean face forces the
geometric residue there to vanish in every stratum chart. -/
theorem residue_zero_of_numerator_zero {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space}
    (a : LogarithmicForm D V (I.card + q))
    (t : (intersectionModel D I).analytic.space) (ht : t ∈ cleanOpen D I V)
    (hsrc : (intersectionModel D I).map t ∈ c.chart.val.source)
    (h : I.card ≤ c.branches)
    (hlabels : ∀ j : Fin I.card, c.label (s (Fin.castLE h j)) = orderedLabel I j)
    {N : Coordinates X → Alt X (I.card + q)}
    (hN : AnalyticAt ℂ N (c.chart.val ((intersectionModel D I).map t)))
    (heq : ∀ᶠ z in 𝓝 (c.chart.val ((intersectionModel D I).map t)),
      localEquation c z ≠ 0 → N z = localEquation c z • a.val.val c.chart z)
    (hzero : N (c.chart.val ((intersectionModel D I).map t)) = 0)
    (e : Chart (intersectionModel D I).analytic) (he : t ∈ e.val.source) :
    raw a e (e.val t) = 0 := by
  let y := (intersectionModel D I).map t
  let b := ordered_chart c s ((intersectionModel D I).underlying t) hsrc h hlabels
  let f := chart b
  let L := changeCoordinates c s
  let N' := Sec02ResidueLinearChart.transport L N
  have hf : t ∈ f.val.source := (source_iff b t).mpr (by
    change y ∈ (PermutedAdaptedChart.chart c s).chart.val.source
    rw [PermutedAdaptedChart.source]
    exact hsrc)
  have htN := transport_numerator c s a y ht.1 hsrc hN heq
  have hb₁ : AnalyticAt ℂ N' (b.adapted.chart.val y) := htN.1
  have hb₂ : ∀ᶠ w in 𝓝 (b.adapted.chart.val y), localEquation b.adapted w ≠ 0 →
      N' w = localEquation b.adapted w • a.val.val b.adapted.chart w := htN.2
  have hN₀ : N' (b.adapted.chart.val y) = 0 := by
    change (N (L.symm (L (c.chart.val y)))).compContinuousLinearMap L.symm.toContinuousLinearMap = 0
    rw [L.symm_apply_apply, hzero] <;> ext v <;> rfl
  let E := (intersectionBoundary D I).divisor
  let e' := Sec02OrderedResidueBoundary.adapted t b
  have htail : tailEquation b (b.adapted.chart.val y) ≠ 0 := by
    rw [equation_on_slice t b t]
    have hz : f.val t ∈ e'.chart.val.target := f.val.map_source hf
    apply (equation_ne_iff E e' (f.val t) hz).mpr
    change f.val.symm (f.val t) ∈ E.openComplement
    rw [f.val.left_inv hf]
    exact ht.2
  let hc := clean_of_boundary_complement D I t ht.2
  have hC := contract_numerator b a t ht hf hb₁ hb₂
  have hf₀ : value a t ht.1 hc f = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    have hval := congrArg (fun A : Alt (intersectionModel D I).analytic q => A v) hC
    change N' (b.adapted.chart.val y) (Fin.append (normal b) (fun j => ambientEmbedding b (v j))) =
      tailEquation b (b.adapted.chart.val y) * value a t ht.1 hc f v at hval
    rw [hN₀] at hval
    exact (mul_eq_zero.mp hval.symm).resolve_left htail
  rw [raw_value a ht e he]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [value_chart_change ht.1 hc e f he hf v, hf₀] <;> rfl

#print axioms transport_numerator
#print axioms inverse_normal
#print axioms numerator_eval_eq_zero
#print axioms residue_zero_of_numerator_zero

end CodexAIGC.Sec02ResidueNumeratorPermutation
