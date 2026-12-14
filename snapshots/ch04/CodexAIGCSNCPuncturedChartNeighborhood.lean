import CodexAIGCPuncturedProductLocalComparison
import CodexAIGCCh04Sec01StatementsBase

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.SNCPuncturedChartNeighborhood

open TopologicalSpace Set Metric
  MixedHodge.PetersSteenbrink.Ch04 PuncturedProductLocalComparison

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- Exactly the normal chart coordinates that vanish at the original point. -/
def activeCoordinates {x : X.space} (c : AdaptedChart D.component x) : Finset (Fin X.dimension) :=
  Finset.univ.filter fun i => i.val < c.branches ∧ c.chart.val x i = 0

theorem center_zero {x : X.space} (c : AdaptedChart D.component x)
    {i : Fin X.dimension} (hi : i ∈ activeCoordinates D c) : c.chart.val x i = 0 :=
  (Finset.mem_filter.1 hi).2.2

private theorem complement_iff {x y : X.space} (c : AdaptedChart D.component x)
    (hy : y ∈ c.chart.val.source) : y ∈ D.openComplement ↔
      ∀ i : Fin c.branches, c.chart.val y (Fin.castLE c.branches_le i) ≠ 0 := by
  change y ∉ ⋃ i, D.component i ↔ _
  constructor
  · intro h i hi
    exact h (mem_iUnion.2 ⟨c.label i, (c.component_equation (c.label i) y hy).2 ⟨i,rfl,hi⟩⟩)
  · intro h hD
    obtain ⟨i, hi⟩ := mem_iUnion.1 hD
    obtain ⟨j, _, hj⟩ := (c.component_equation i y hy).1 hi
    exact h j hj

/-- Every actual adapted chart supplies cofinal punctured polydisks, with
its original coordinates as the forward homeomorphism. -/
theorem neighborhoods {x : X.space} (V : Opens X.space) (hx : x ∈ V)
    (c : AdaptedChart D.component x) :
    ∃ (W : Opens X.space) (r : ℝ), W ≤ V ∧ x ∈ W ∧ 0 < r ∧
      (W : Set X.space) ⊆ c.chart.val.source ∧
      ∃ e : (W ⊓ D.openComplement : Opens X.space) ≃ₜ
          ↥(domain (activeCoordinates D c) (c.chart.val x) r),
        ∀ y, (e y).val = c.chart.val y.val := by
  classical
  let f := c.chart.val
  let K := activeCoordinates D c
  let J : Finset (Fin X.dimension) := Finset.univ.filter fun i => i.val < c.branches ∧ f x i ≠ 0
  let U : Set (Coordinates X) := ⋂ i ∈ J, {z | z i ≠ 0}
  have hU : IsOpen U := isOpen_biInter_finset (fun i _ =>
    (isOpen_ne (x := (0 : ℂ))).preimage
      ((ContinuousLinearMap.proj i : Coordinates X →L[ℂ] ℂ).continuous))
  let O := (f.target ∩ f.symm ⁻¹' (V : Set X.space)) ∩ U
  have hO : IsOpen O := (f.isOpen_inter_preimage_symm V.isOpen).inter hU
  have hxO : f x ∈ O := by
    refine ⟨⟨f.map_source c.contains, ?_⟩, ?_⟩
    · change f.symm (f x) ∈ V
      rw [f.left_inv c.contains]
      exact hx
    · exact mem_iInter.2 (fun i => mem_iInter.2 (fun hi => (Finset.mem_filter.1 hi).2.2))
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hO (f x) hxO
  let W : Opens X.space := ⟨f.source ∩ f ⁻¹' ball (f x) r, f.isOpen_inter_preimage isOpen_ball⟩
  have hWV : W ≤ V := by
    intro y hy
    have h := (hB hy.2).1.2
    change f.symm (f y) ∈ V at h
    rwa [f.left_inv hy.1] at h
  have hP (z : Coordinates X) : z ∈ domain K (f x) r ↔ z ∈ ball (f x) r ∧
      ∀ i : Fin c.branches, z (Fin.castLE c.branches_le i) ≠ 0 := by
    change z ∈ Set.pi univ (fun i => if i ∈ K then ball (f x i) r \ {0} else ball (f x i) r) ↔ _
    rw [ball_pi _ hr]
    simp only [mem_pi, mem_univ, true_implies]
    constructor
    · intro h
      have hball : ∀ i, z i ∈ ball (f x i) r := by
        intro i
        by_cases hi : i ∈ K
        · simpa only [if_pos hi] using (show z i ∈ ball (f x i) r from
            (show z i ∈ ball (f x i) r \ {0} by simpa only [if_pos hi] using h i).1)
        · simpa only [if_neg hi] using h i
      refine ⟨hball, fun i => ?_⟩
      let j := Fin.castLE c.branches_le i
      by_cases h0 : f x j = 0
      · have hk : j ∈ K := Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt, h0⟩
        have hj : z j ∈ ball (f x j) r \ {0} := by simpa only [if_pos hk] using h j
        exact fun he => hj.2 (mem_singleton_iff.2 he)
      · have hj : j ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt, h0⟩
        have hz : z ∈ ball (f x) r := by
          rw [ball_pi _ hr]
          exact mem_pi.2 (fun i _ => hball i)
        exact mem_iInter.1 (mem_iInter.1 (hB hz).2 j) hj
    · rintro ⟨hb, hn⟩ i
      by_cases hi : i ∈ K
      · rw [if_pos hi]
        obtain ⟨hi', _⟩ := (Finset.mem_filter.1 hi).2
        let j : Fin c.branches := ⟨i.val, hi'⟩
        have hcast : Fin.castLE c.branches_le j = i := Fin.ext rfl
        exact ⟨hb i, fun he => hn j (by rw [hcast]; exact mem_singleton_iff.1 he)⟩
      · rw [if_neg hi]
        exact hb i
  let inv : ↥(domain K (f x) r) → (W ⊓ D.openComplement : Opens X.space) := by
    intro z
    have hz := (hP z.val).1 z.property
    have ht := (hB hz.1).1.1
    have hs := f.map_target ht
    refine ⟨f.symm z.val, ⟨hs, ?_⟩, (complement_iff D c hs).2 ?_⟩
    · change f (f.symm z.val) ∈ ball (f x) r
      rw [f.right_inv ht]
      exact hz.1
    · change ∀ i : Fin c.branches, f (f.symm z.val) (Fin.castLE c.branches_le i) ≠ 0
      rw [f.right_inv ht]
      exact hz.2
  let e : (W ⊓ D.openComplement : Opens X.space) ≃ₜ ↥(domain K (f x) r) :=
    { toFun := fun y => ⟨f y.val, (hP (f y.val)).2 ⟨y.property.1.2,
        (complement_iff D c y.property.1.1).1 y.property.2⟩⟩
      invFun := inv
      left_inv := fun y => Subtype.ext (f.left_inv y.property.1.1)
      right_inv := fun z => Subtype.ext (f.right_inv (hB ((hP z.val).1 z.property).1).1.1)
      continuous_toFun := (f.continuousOn.comp_continuous
        continuous_subtype_val (fun y => y.property.1.1)).subtype_mk _
      continuous_invFun := (f.symm.continuousOn.comp_continuous continuous_subtype_val
        (fun z => (hB ((hP z.val).1 z.property).1).1.1)).subtype_mk _ }
  exact ⟨W, r, hWV, ⟨c.contains, mem_ball_self hr⟩, hr, fun _ hy => hy.1, e, fun _ => rfl⟩

#print axioms center_zero
#print axioms neighborhoods

end CodexAIGC.SNCPuncturedChartNeighborhood
