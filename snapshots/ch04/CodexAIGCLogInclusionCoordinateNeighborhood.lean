import CodexAIGCHolomorphicChartRealization
import CodexAIGCSimplePoleFixedChartProbe

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Metric Set TopologicalSpace

namespace CodexAIGC.LogInclusionCoordinateNeighborhood

open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
  {x : X.space} (c : AdaptedChart D.component x)

set_option maxHeartbeats 650000 in
/-- In the actual adapted chart, choose a common ball contained in the
given coordinate neighborhood and identify its cutout by the divisor. -/
theorem neighborhoods (V : Opens X.space) (hx : x ∈ V)
    (Q : Set (Coordinates X)) (hQ : IsOpen Q) (hxQ : c.chart.val x ∈ Q)
    (K : Finset (Fin X.dimension)) (hK : ∀ i, i ∈ K ↔ i.val < c.branches ∧ c.chart.val x i = 0) :
    ∃ (W : Opens X.space) (r : ℝ), W ≤ V ∧ x ∈ W ∧ (W : Set X.space) ⊆ c.chart.val.source ∧
      0 < r ∧ ball (c.chart.val x) r ⊆ Q ∧
      chartDomain X W c.chart = ball (c.chart.val x) r ∧
      chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart =
        ball (c.chart.val x) r ∩ {z | ∀ i ∈ K, z i ≠ 0} := by
  classical
  let f := c.chart.val
  let J : Finset (Fin X.dimension) := Finset.univ.filter (fun i => i.val < c.branches ∧ i ∉ K)
  let U := ⋂ i ∈ J, {z : Coordinates X | z i ≠ 0}
  have hU : IsOpen U := isOpen_biInter_finset (fun i _ =>
    (isOpen_ne (x := (0 : ℂ))).preimage
      ((ContinuousLinearMap.proj i : Coordinates X →L[ℂ] ℂ).continuous))
  have hxU : f x ∈ U := by
    apply mem_iInter.2
    intro i
    apply mem_iInter.2
    intro hi
    obtain ⟨hB,hN⟩ := (Finset.mem_filter.1 hi).2
    exact fun he => hN ((hK i).2 ⟨hB,he⟩)
  let O := (chartDomain X V c.chart ∩ Q) ∩ U
  have hO : IsOpen O := ((HolomorphicChartRealization.domain_open (V := V) c.chart).inter hQ).inter hU
  have hxO : f x ∈ O :=
    ⟨⟨HolomorphicChartRealization.value_mem c.chart hx c.contains,hxQ⟩,hxU⟩
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.1 hO (f x) hxO
  let B := ball (f x) r
  let W : Opens X.space := ⟨f.source ∩ f ⁻¹' B, f.isOpen_inter_preimage isOpen_ball⟩
  have hWV : W ≤ V := by
    intro y hy
    have ht := (hB hy.2).1.1.2
    change f.symm (f y) ∈ interior (V : Set X.space) at ht
    rw [f.left_inv hy.1, V.isOpen.interior_eq] at ht
    exact ht
  have hWB : chartDomain X W c.chart = B := by
    ext z
    change z ∈ f.target ∩ f.symm ⁻¹' interior (W : Set X.space) ↔ z ∈ B
    rw [W.isOpen.interior_eq]
    constructor
    · rintro ⟨hz,_,h⟩
      change f (f.symm z) ∈ B at h
      rwa [f.right_inv hz] at h
    · intro hz
      have ht := (hB hz).1.1.1
      refine ⟨ht,f.map_target ht,?_⟩
      change f (f.symm z) ∈ B
      rwa [f.right_inv ht]
  have hEq (z : Coordinates X) (hz : z ∈ B) :
      localEquation c z ≠ 0 ↔ ∀ i ∈ K, z i ≠ 0 := by
    unfold localEquation
    constructor
    · intro h i hi
      let j : Fin c.branches := ⟨i.val,((hK i).1 hi).1⟩
      have hj : Fin.castLE c.branches_le j = i := Fin.ext rfl
      exact hj ▸ (Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ j))
    · intro hn
      apply Finset.prod_ne_zero_iff.2
      intro j _
      let i := Fin.castLE c.branches_le j
      by_cases hi : i ∈ K
      · exact hn i hi
      · have hJ : i ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _,j.isLt,hi⟩
        exact mem_iInter.1 (mem_iInter.1 (hB hz).2 i) hJ
  refine ⟨W,r,hWV,⟨c.contains,mem_ball_self hr⟩,fun _ hy => hy.1,hr,
    fun z hz => (hB hz).1.2,hWB,?_⟩
  ext z
  change z ∈ f.target ∩ f.symm ⁻¹' interior
      ((W : Set X.space) ∩ (D.openComplement : Set X.space)) ↔
    z ∈ B ∩ {z | ∀ i ∈ K, z i ≠ 0}
  rw [interior_inter, W.isOpen.interior_eq, D.openComplement.isOpen.interior_eq]
  constructor
  · rintro ⟨hzt,hw,hd⟩
    have hzW : z ∈ chartDomain X W c.chart :=
      ⟨hzt, by rwa [W.isOpen.interior_eq]⟩
    have hzB : z ∈ B := hWB ▸ hzW
    have hne := (SimplePoleFixedChartProbe.equation_ne_iff D c z hzt).2 hd
    exact ⟨hzB,(hEq z hzB).1 hne⟩
  · rintro ⟨hzB,hn⟩
    have hzW : z ∈ chartDomain X W c.chart := hWB.symm ▸ hzB
    refine ⟨hzW.1,?_ ,?_⟩
    · have hw := hzW.2
      rwa [W.isOpen.interior_eq] at hw
    · exact (SimplePoleFixedChartProbe.equation_ne_iff D c z hzW.1).1 ((hEq z hzB).2 hn)

#print axioms neighborhoods

end CodexAIGC.LogInclusionCoordinateNeighborhood
