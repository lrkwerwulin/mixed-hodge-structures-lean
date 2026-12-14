import CodexAIGCHolomorphicCoordinateFunctions
import CodexAIGCPeriodicHolomorphicConstants
import CodexAIGCHolomorphicFunctionComposition
import CodexAIGCChartEquationRatio

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter TopologicalSpace Opposite
open scoped Topology

namespace CodexAIGC.MeromorphicFractions
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.HolomorphicFunctionComposition
open HolomorphicCoordinateFunctions

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private def rebase {x y : X.space} (c : AdaptedChart D.component x)
    (hy : y ∈ c.chart.val.source) : AdaptedChart D.component y where
  chart := c.chart
  contains := hy
  branches := c.branches
  branches_le := c.branches_le
  label := c.label
  component_equation := c.component_equation

theorem equation_ne_zero {x y : X.space} (c : AdaptedChart D.component x)
    (hc : y ∈ c.chart.val.source) (hy : y ∈ D.openComplement) :
    localEquation c (c.chart.val y) ≠ 0 := by
  unfold localEquation
  apply Finset.prod_ne_zero_iff.mpr
  intro j _ hz
  have h := (c.component_equation (c.label j) y hc).mpr ⟨j, rfl, hz⟩
  apply hy
  exact Set.mem_iUnion.mpr ⟨c.label j, h⟩

theorem exists_inverse {W : Opens X.space} {x : X.space}
    (c : AdaptedChart D.component x) (hW : (W : Set X.space) ⊆ c.chart.val.source)
    (t : HolomorphicFunction X W) (u : (HolomorphicFunction X W)ˣ)
    (ht : ∀ y : W, t.val y = u.val.val y * localEquation c (c.chart.val y.val)) :
    ∃ q : MeromorphicFunction D W,
      ∀ y : ↥(W ⊓ D.openComplement), q.val.val y =
        (t.val ⟨y.val, y.property.1⟩)⁻¹ := by
  have hu (y : W) : u.val.val y * u.inv.val y = 1 :=
    congrArg (fun f : HolomorphicFunction X W => f.val y) u.val_inv
  have hun (y : W) : u.val.val y ≠ 0 := by
    intro h
    have h' := hu y
    rw [h, zero_mul] at h'
    exact zero_ne_one h'
  let S := W ⊓ D.openComplement
  let f := functionRestrict X (show S ≤ W from inf_le_left) t
  have hf (y : S) : f.val y ≠ 0 := by
    change t.val ⟨y.val, y.property.1⟩ ≠ 0
    rw [ht]
    exact mul_ne_zero (hun _) (equation_ne_zero D c (hW y.property.1) y.property.2)
  let inv := MixedHodge.HolomorphicFunctionComposition.map X S f Inv.inv (fun y => analyticAt_inv (hf y))
  refine ⟨⟨inv, ?_⟩, fun _ => rfl⟩
  intro z
  let b := rebase D c (hW z.property)
  refine ⟨W, le_rfl, z.property, b, hW, 1, u.inv, ?_⟩
  intro y hy
  change u.inv.val y = (localEquation c (c.chart.val y.val))^1 * (t.val y)⁻¹
  rw [pow_one, ht]
  have he := equation_ne_zero D c (hW y.property) hy
  apply (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero (hun y) he)).2
  calc
    _ = (u.val.val y * u.inv.val y) * localEquation c (c.chart.val y.val) := by ring
    _ = _ := by rw [hu, one_mul]

theorem clear_denominator {V U A : Opens X.space} {x : X.space} (hxA : x ∈ A) (hxU : x ∈ U)
    (hAV : A ≤ V) (c : AdaptedChart D.component x) (hAc : (A : Set X.space) ⊆ c.chart.val.source)
    (t : HolomorphicFunction X V) (u : (HolomorphicFunction X A)ˣ)
    (ht : ∀ y : A, t.val ⟨y.val, hAV y.property⟩ = u.val.val y * localEquation c (c.chart.val y.val))
    (f : MeromorphicFunction D U) :
    ∃ (W : Opens X.space) (hWV : W ≤ V) (hWU : W ≤ U), x ∈ W ∧
      ∃ (n : ℕ) (g : HolomorphicFunction X W), ∀ (y : W) (hy : y.val ∈ D.openComplement),
        g.val y = f.val.val ⟨y.val, hWU y.property, hy⟩ * (t.val ⟨y.val, hWV y.property⟩)^n := by
  obtain ⟨B,hBU,hxB,b,hBc,n,k,hk⟩ := f.property ⟨x,hxU⟩
  obtain ⟨q,hq,_,hr⟩ := ChartEquationRatio.exists_ratio c.chart b.chart
    (fun j => Fin.castLE c.branches_le j) (fun j => Fin.castLE b.branches_le j)
    c.label b.label D.component x c.contains b.contains
    c.component_equation b.component_equation
  have hloc : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ q (c.chart.val y) ∧
      localEquation c (c.chart.val y) = q (c.chart.val y) * localEquation b (b.chart.val y) := by
    have hc := (c.chart.val.continuousAt c.contains).tendsto
    filter_upwards [c.chart.val.open_source.mem_nhds c.contains,
      hc.eventually (hq.eventually_analyticAt.and hr)] with y hy hel
    refine ⟨hel.1, ?_⟩
    simpa only [localEquation, c.chart.val.left_inv hy] using hel.2
  obtain ⟨P,hP,hPo,hxP⟩ := eventually_nhds_iff.mp hloc
  let W : Opens X.space := (A ⊓ B) ⊓ ⟨P,hPo⟩
  have hWA : W ≤ A := fun _ hy => hy.1.1
  have hWB : W ≤ B := fun _ hy => hy.1.2
  have hWc : (W : Set X.space) ⊆ c.chart.val.source := fun _ hy => hAc (hWA hy)
  have hqW : AnalyticOnNhd ℂ q (chartDomain X W c.chart) := by
    intro z hz
    let y := c.chart.val.symm z
    have hy : y ∈ W := interior_subset hz.2
    have ha := (hP y hy.2).1
    change AnalyticAt ℂ q (c.chart.val (c.chart.val.symm z)) at ha
    rwa [c.chart.val.right_inv hz.1] at ha
  let Q := fromCoordinates c.chart W hWc q hqW
  let G := functionRestrict X hWB k * (functionRestrict X hWA u.val * Q)^n
  refine ⟨W, hWA.trans hAV, hWB.trans hBU, ⟨⟨hxA,hxB⟩,hxP⟩, n,G, ?_⟩
  intro y hy
  let ya : A := ⟨y.val,hWA y.property⟩
  let yb : B := ⟨y.val,hWB y.property⟩
  change k.val yb * (u.val.val ya * Q.val y)^n =
    f.val.val ⟨y.val,hBU yb.property,hy⟩ * (t.val ⟨y.val,hAV ya.property⟩)^n
  rw [hk yb hy, fromCoordinates_at, ht ya, (hP y.val y.property.2).2]
  simp only [mul_pow]
  ring

theorem restrict_injective (V : Opens X.space) :
    Function.Injective (functionRestrict X (show V ⊓ D.openComplement ≤ V from inf_le_left)) := by
  intro a b hab
  let E : Set V := {y | a.val y = b.val y}
  have hE : IsClosed E := isClosed_eq (PeriodicHolomorphicConstants.continuous a)
    (PeriodicHolomorphicConstants.continuous b)
  have hsub : (Subtype.val ⁻¹' (D.openComplement : Set X.space) : Set V) ⊆ E := by
    intro y hy
    exact congrArg
      (fun f : HolomorphicFunction X (V ⊓ D.openComplement) => f.val ⟨y.val, y.property, hy⟩) hab
  have hh := closure_minimal hsub hE
  rw [(PeriodicHolomorphicConstants.preimage_dense D V).closure_eq] at hh
  apply Subtype.ext
  funext y
  exact hh (Set.mem_univ y)

end CodexAIGC.MeromorphicFractions

#print axioms CodexAIGC.MeromorphicFractions.exists_inverse
#print axioms CodexAIGC.MeromorphicFractions.clear_denominator
#print axioms CodexAIGC.MeromorphicFractions.restrict_injective
