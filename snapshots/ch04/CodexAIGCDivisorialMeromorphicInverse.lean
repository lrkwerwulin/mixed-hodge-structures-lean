import CodexAIGCAnalyticCoordinateFactorization
import CodexAIGCHolomorphicCoordinateFunctions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter TopologicalSpace
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.HolomorphicCoordinateFunctions

namespace CodexAIGC.DivisorialMeromorphicInverse

variable {X : AnalyticManifold}

/-- The local factors use the branch indices of the actual adapted chart. -/
theorem chart_factor (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (a : HolomorphicFunction X V) (hn : ∀ y : V, y.val ∈ D.openComplement → a.val y ≠ 0)
    (x : V) (c : AdaptedChart D.component x.val) :
    ∃ (k : Fin c.branches → ℕ) (u : Coordinates X → ℂ),
      AnalyticAt ℂ u (c.chart.val x.val) ∧ u (c.chart.val x.val) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (c.chart.val x.val), value c.chart V a z =
        (∏ i : Fin c.branches, z (Fin.castLE c.branches_le i) ^ k i) * u z := by
  classical
  let z₀ := c.chart.val x.val
  let j (i : Fin c.branches) := Fin.castLE c.branches_le i
  have hj : Function.Injective j := fun a b h =>
    Fin.ext (congrArg (fun i : Fin X.dimension => i.val) h)
  let active := Finset.univ.filter (fun i : Fin c.branches => z₀ (j i) = 0)
  let S := active.image j
  have hS (i : Fin X.dimension) (hi : i ∈ S) : z₀ i = 0 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp ha).2
  have hz : z₀ ∈ chartDomain X V c.chart := coordinate_mem c.chart V x c.contains
  have hInactive : ∀ᶠ z in 𝓝 z₀, ∀ i : Fin c.branches, z₀ (j i) ≠ 0 → z (j i) ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases h : z₀ (j i) = 0
    · exact Eventually.of_forall (fun _ h' => (h' h).elim)
    · exact ((continuous_apply (j i)).continuousAt.eventually_ne h).mono (fun _ h _ => h)
  have hOff : ∀ᶠ z in 𝓝 z₀, (∀ i ∈ S, z i ≠ 0) → value c.chart V a z ≠ 0 := by
    filter_upwards [(c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz,
      hInactive] with z hz hInactive
    intro hco
    rw [value_from_coordinates c.chart V a z hz]
    apply hn
    intro hsupp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hsupp
    obtain ⟨b, _, hb⟩ := (c.component_equation i _ (c.chart.val.map_target hz.1)).mp hi
    have hb' : z (j b) = 0 := by simpa only [j, c.chart.val.right_inv hz.1] using hb
    have ha : b ∈ active := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, not_not.mp (fun hn => hInactive b hn hb')⟩
    exact hco (j b) (Finset.mem_image_of_mem j ha) hb'
  obtain ⟨k, u, hu, hun, he⟩ :=
    AnalyticCoordinateFactorization.factor S hS (value_analytic c.chart V a _ hz) hOff
  refine ⟨fun i => if z₀ (j i) = 0 then k (j i) else 0, u, hu, hun, ?_⟩
  filter_upwards [he] with z h
  rw [h, show (∏ i ∈ S, z i ^ k i) =
      ∏ i : Fin c.branches, z (j i) ^ (if z₀ (j i) = 0 then k (j i) else 0) by
    rw [Finset.prod_image (fun a _ b _ h => hj h)]
    simp only [active, Finset.prod_filter, pow_ite, pow_zero]]

private theorem clear_product {n : ℕ} (a : Fin n → ℂ) (k : Fin n → ℕ)
    (N : ℕ) (hk : ∀ i, k i ≤ N) (u : ℂ) (hu : u ≠ 0) :
    ((∏ i, a i ^ (N - k i)) * u⁻¹) * ((∏ i, a i ^ k i) * u) =
      (∏ i, a i) ^ N := by
  calc
    _ = ((∏ i, a i ^ (N - k i)) * ∏ i, a i ^ k i) * (u⁻¹ * u) := by ring
    _ = (∏ i, a i) ^ N := by
      rw [inv_mul_cancel₀ hu, mul_one, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i hi
      rw [← pow_add, Nat.sub_add_cancel (hk i)]

/-- An inverse of a holomorphic function that is nonzero off the boundary
satisfies the original finite-order meromorphic pole condition. -/
theorem pole (D : SimpleNormalCrossingDivisor X) (V : Opens X.space)
    (a : HolomorphicFunction X V) (hn : ∀ y : V, y.val ∈ D.openComplement → a.val y ≠ 0)
    (g : HolomorphicFunction X (V ⊓ D.openComplement))
    (hg : ∀ y : (V ⊓ D.openComplement : Opens X.space),
      g.val y = (a.val ⟨y.val, y.property.1⟩)⁻¹) :
    MeromorphicPoleCondition D V g := by
  intro x
  let c := Classical.choice (D.adapted x.val)
  obtain ⟨k, u, hu, hun, hfact⟩ := chart_factor D V a hn x c
  have hlocal : ∀ᶠ y in 𝓝 x.val, y ∈ V ∧ y ∈ c.chart.val.source ∧
      AnalyticAt ℂ u (c.chart.val y) ∧ u (c.chart.val y) ≠ 0 ∧
      value c.chart V a (c.chart.val y) =
        (∏ i : Fin c.branches, c.chart.val y (Fin.castLE c.branches_le i) ^ k i) *
          u (c.chart.val y) := by
    have ht := (c.chart.val.continuousAt c.contains).tendsto
    filter_upwards [V.isOpen.mem_nhds x.property, c.chart.val.open_source.mem_nhds c.contains,
      ht.eventually (hu.eventually_analyticAt.and ((hu.continuousAt.eventually_ne hun).and hfact))]
      with y hy hs h
    exact ⟨hy, hs, h⟩
  obtain ⟨W, hW, ho, hxW⟩ := eventually_nhds_iff.mp hlocal
  let O : Opens X.space := ⟨W, ho⟩
  have hOV : O ≤ V := fun y hy => (hW y hy).1
  have hOC : (O : Set X.space) ⊆ c.chart.val.source := fun y hy => (hW y hy).2.1
  let N := ∑ i : Fin c.branches, k i
  let q (z : Coordinates X) :=
    (∏ i : Fin c.branches, z (Fin.castLE c.branches_le i) ^ (N - k i)) * (u z)⁻¹
  have hq : AnalyticOnNhd ℂ q (chartDomain X O c.chart) := by
    intro z hz
    have h := (hW (c.chart.val.symm z) (interior_subset hz.2)).2.2
    rw [c.chart.val.right_inv hz.1] at h
    exact (Finset.univ.analyticAt_fun_prod (fun i _ =>
      ((ContinuousLinearMap.proj (Fin.castLE c.branches_le i) :
        Coordinates X →L[ℂ] ℂ).analyticAt _).pow _)).mul (h.1.inv h.2.1)
  refine ⟨O, hOV, hxW, c, hOC, N, fromCoordinates c.chart O hOC q hq, ?_⟩
  intro y hy
  rw [fromCoordinates_at, hg]
  have ha := hn ⟨y.val, hOV y.property⟩ hy
  apply (eq_mul_inv_iff_mul_eq₀ ha).mpr
  have h := (hW y.val y.property).2.2.2.2
  rw [value_at c.chart V a ⟨y.val, hOV y.property⟩ (hOC y.property)] at h
  rw [h]
  exact clear_product _ k N (fun i => Finset.single_le_sum (fun j _ => Nat.zero_le (k j))
    (Finset.mem_univ i)) _ (hW y.val y.property).2.2.2.1

end CodexAIGC.DivisorialMeromorphicInverse

#print axioms CodexAIGC.DivisorialMeromorphicInverse.pole
