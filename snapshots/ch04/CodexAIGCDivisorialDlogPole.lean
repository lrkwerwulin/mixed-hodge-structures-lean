import CodexAIGCDivisorialDlogCoordinates
import CodexAIGCMeromorphicFractions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set Filter TopologicalSpace
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.HolomorphicCoordinateFunctions

namespace CodexAIGC.DivisorialDlogPole

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
variable {V : Opens X.space}
local notation "puncture" => (V ⊓ D.openComplement : Opens X.space)

/-- Multiply the logarithmic derivative of a monomial times a unit by the reduced
equation. Each branch contributes the product of the other coordinates. -/
private def numerator {x : X.space} (c : AdaptedChart D.component x)
    {W : Set X.space} (hW : W ⊆ c.chart.val.source) (k : Fin c.branches → ℕ)
    (u : Coordinates X → ℂ) (hu : ∀ y ∈ interior W, AnalyticAt ℂ u (c.chart.val y))
    (hn : ∀ y ∈ interior W, u (c.chart.val y) ≠ 0) : HolomorphicForm X W 1 := by
  classical
  let j (i : Fin c.branches) := Fin.castLE c.branches_le i
  let coord (i : Fin c.branches) (w : Coordinates X) : ℂ := w (j i)
  have hcoord (i : Fin c.branches) (z : Coordinates X) : AnalyticAt ℂ (coord i) z :=
    (ContinuousLinearMap.proj (j i) : Coordinates X →L[ℂ] ℂ).analyticAt z
  let B := HolomorphicChartOperations.dlog c.chart hW u hu hn
  exact HolomorphicLocalScalarProduct.form c.chart hW (localEquation c)
      (fun y hy => Finset.univ.analyticAt_fun_prod (fun i _ => hcoord i _)) B +
    ∑ i : Fin c.branches, HolomorphicLocalScalarProduct.form c.chart hW
      (fun w => (k i : ℂ) * ∏ l ∈ Finset.univ.erase i, coord l w)
      (fun y hy => analyticAt_const.mul ((Finset.univ.erase i).analyticAt_fun_prod
        (fun l _ => hcoord l _)))
      (formDerivative X W 0 (HolomorphicChartOperations.scalar c.chart hW (coord i)
        (fun y hy => hcoord i _)))

private theorem numerator_formula {x : X.space} (c : AdaptedChart D.component x)
    {W : Set X.space} (hW : W ⊆ c.chart.val.source) (k : Fin c.branches → ℕ)
    (u : Coordinates X → ℂ) (hu : ∀ y ∈ interior W, AnalyticAt ℂ u (c.chart.val y))
    (hun : ∀ y ∈ interior W, u (c.chart.val y) ≠ 0)
    (z : Coordinates X) (hz : z ∈ chartDomain X W c.chart) (heq : localEquation c z ≠ 0) :
    (numerator c hW k u hu hun).val c.chart z =
      localEquation c z • DlogProductRule.value
        (fun w => (∏ i : Fin c.branches, w (Fin.castLE c.branches_le i) ^ k i) * u w) z := by
  classical
  let j (i : Fin c.branches) := Fin.castLE c.branches_le i
  let coord (i : Fin c.branches) (w : Coordinates X) : ℂ := w (j i)
  have hcoord (i : Fin c.branches) : AnalyticAt ℂ (coord i) z :=
    (ContinuousLinearMap.proj (j i) : Coordinates X →L[ℂ] ℂ).analyticAt z
  have hn (i : Fin c.branches) : coord i z ≠ 0 :=
    Finset.prod_ne_zero_iff.mp heq i (Finset.mem_univ i)
  have hau : AnalyticAt ℂ u z := by
    simpa only [c.chart.val.right_inv hz.1] using hu _ hz.2
  have hnu : u z ≠ 0 := by
    simpa only [c.chart.val.right_inv hz.1] using hun _ hz.2
  have happ : (fun w : Coordinates X => (∏ i : Fin c.branches, w (j i) ^ k i) * u w) =
      fun w => (∏ i : Fin c.branches, coord i w ^ k i) * u w := rfl
  let qp (w : Coordinates X) : ℂ := ∏ i : Fin c.branches, coord i w ^ k i
  have hp (i : Fin c.branches) : AnalyticAt ℂ (fun w => coord i w ^ k i) z :=
    (hcoord i).pow (k i)
  have hpa : AnalyticAt ℂ qp z := Finset.univ.analyticAt_fun_prod (fun i _ => hp i)
  have hpn : qp z ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hn i))
  have hsum : DlogProductRule.value qp z =
      ∑ i : Fin c.branches, DlogProductRule.value (fun w => coord i w ^ k i) z :=
    AnalyticDlog.prod Finset.univ (fun i w => coord i w ^ k i) z
      (fun i _ => hp i) (fun i _ => pow_ne_zero _ (hn i))
  rw [happ, DlogProductRule.mul qp u z hpa.differentiableAt hau.differentiableAt hpn hnu,
    hsum, smul_add, Finset.smul_sum, add_comm]
  unfold numerator
  simp only [Submodule.coe_add, Submodule.coe_sum, Pi.add_apply, Finset.sum_apply]
  rw [HolomorphicLocalScalarProduct.formula _ _ _ _ _ _ _ hz,
    HolomorphicChartOperations.dlog_formula _ _ _ _ _ _ hz, c.chart.val.right_inv hz.1]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [HolomorphicLocalScalarProduct.formula _ _ _ _ _ _ _ hz,
    HolomorphicChartOperations.derivative_formula _ _ _ _ _ hz, c.chart.val.right_inv hz.1,
    AnalyticDlog.pow _ _ (hcoord i) (hn i)]
  rw [show (k i • DlogProductRule.value (coord i) z) =
      (k i : ℂ) • DlogProductRule.value (coord i) z from (Nat.cast_smul_eq_nsmul ℂ _ _).symm]
  rw [DlogProductRule.value,
    smul_smul, smul_smul]
  congr 1
  have he : (∏ l ∈ Finset.univ.erase i, coord l z) * coord i z = localEquation c z :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  rw [← he]
  field_simp [hn i] <;> ring

theorem pole (a : HolomorphicFunction X V) (g : HolomorphicFunction X puncture)
    (hg : ∀ y : puncture, g.val y = (a.val ⟨y.val, y.property.1⟩)⁻¹)
    (ha : ∀ y : V, y.val ∈ D.openComplement → a.val y ≠ 0) :
    HasSimplePole D V 1 (DivisorialDlogCoordinates.raw (D := D) a g) := by
  classical
  intro x hx
  let c := Classical.choice (D.adapted x)
  obtain ⟨k, u, hu, hun, hfact⟩ := DivisorialMeromorphicInverse.chart_factor D V a ha ⟨x, hx⟩ c
  have hfact' : value c.chart V a =ᶠ[𝓝 (c.chart.val x)]
      (fun w => (∏ i : Fin c.branches, w (Fin.castLE c.branches_le i) ^ k i) * u w) := hfact
  have hloc : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ u (c.chart.val y) ∧ u (c.chart.val y) ≠ 0 ∧
      value c.chart V a =ᶠ[𝓝 (c.chart.val y)]
        (fun w => (∏ i : Fin c.branches, w (Fin.castLE c.branches_le i) ^ k i) * u w) :=
    (c.chart.val.continuousAt c.contains).tendsto.eventually
      (hu.eventually_analyticAt.and ((hu.continuousAt.eventually_ne hun).and hfact'.eventuallyEq_nhds))
  obtain ⟨U,hU,ho,hxU⟩ := eventually_nhds_iff.mp hloc
  let O : Opens X.space := ⟨U,ho⟩
  let b : AdaptedChart D.component x :=
    { chart := RestrictedAnalyticChart.chart c.chart O
      contains := by rw [RestrictedAnalyticChart.source]; exact ⟨c.contains,hxU⟩
      branches := c.branches
      branches_le := c.branches_le
      label := c.label
      component_equation := by
        intro i y hy
        rw [RestrictedAnalyticChart.source] at hy
        exact c.component_equation i y hy.1 }
  have hb (y : X.space) (hy : y ∈ b.chart.val.source) : y ∈ c.chart.val.source ∧ y ∈ U := by
    change y ∈ (RestrictedAnalyticChart.chart c.chart O).val.source at hy
    rw [RestrictedAnalyticChart.source] at hy
    exact hy
  let W : Set X.space := (V : Set X.space) ∩ b.chart.val.source
  have hu' (y : X.space) (hy : y ∈ interior W) : AnalyticAt ℂ u (b.chart.val y) :=
    (hU y (hb y (interior_subset hy).2).2).1
  have hun' (y : X.space) (hy : y ∈ interior W) : u (b.chart.val y) ≠ 0 :=
    (hU y (hb y (interior_subset hy).2).2).2.1
  refine ⟨b, numerator b (show W ⊆ b.chart.val.source from Set.inter_subset_right) k u hu' hun', ?_⟩
  intro z hz
  have hW : z ∈ chartDomain X W b.chart := ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
  have hsub : (V : Set X.space) ∩ b.chart.val.source ∩ D.openComplement ⊆
      (puncture : Set X.space) := fun _ hy => ⟨hy.1.1, hy.2⟩
  have hP : z ∈ chartDomain X puncture b.chart :=
    ⟨hz.1, interior_mono hsub hz.2⟩
  let y := b.chart.val.symm z
  have hyb : y ∈ b.chart.val.source := b.chart.val.map_target hz.1
  have hyD : y ∈ D.openComplement := (interior_subset hz.2).2
  have hez : b.chart.val y = z := b.chart.val.right_inv hz.1
  have hcz : c.chart.val y = z := hez
  have heq : localEquation b z ≠ 0 :=
    hez ▸ MeromorphicFractions.equation_ne_zero D b hyb hyD
  have hv : z ∈ chartDomain X V b.chart := ⟨hz.1, interior_mono Set.inter_subset_left hW.2⟩
  have hvalues : value b.chart V a =ᶠ[𝓝 z] value c.chart V a := by
    filter_upwards [(b.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hv] with w hw
    have hwc : w ∈ chartDomain X V c.chart := by
      refine ⟨?_, hw.2⟩
      have hw' : c.chart.val.symm w ∈ c.chart.val.source :=
        (hb _ (b.chart.val.map_target hw.1)).1
      have hww : c.chart.val (c.chart.val.symm w) = w := b.chart.val.right_inv hw.1
      exact hww ▸ c.chart.val.map_source hw'
    rw [value_from_coordinates b.chart V a w hw, value_from_coordinates c.chart V a w hwc]
    rfl
  have hf := (hU y (hb y hyb).2).2.2
  rw [hcz] at hf
  rw [numerator_formula _ _ _ _ _ _ _ hW heq, DivisorialDlogCoordinates.formula a g hg _ _ hP,
    DlogProductRule.congr (hvalues.trans hf)]

end CodexAIGC.DivisorialDlogPole

#print axioms CodexAIGC.DivisorialDlogPole.pole
