import CodexAIGCPetersSteenbrinkCh04Sec01Statements
import Mathlib.Topology.NhdsWithin

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open TopologicalSpace
namespace CodexAIGC.SNCComplementDense
open MixedHodge.PetersSteenbrink.Ch04

theorem nonzero_coordinates (n : ℕ) :
    Dense {z : Fin n → ℂ | ∀ i, z i ≠ 0} := by
  have h := dense_pi (Set.univ : Set (Fin n))
    (fun _ _ => dense_compl_singleton (0 : ℂ))
  have hs : Set.pi (Set.univ : Set (Fin n)) (fun _ => ({0} : Set ℂ)ᶜ) =
      {z : Fin n → ℂ | ∀ i, z i ≠ 0} := by
    ext z
    simp only [Set.mem_pi,Set.mem_univ,Set.mem_compl_iff,Set.mem_singleton_iff,
      forall_true_left,Set.mem_setOf_eq]
  rw [hs] at h
  exact h

theorem complement {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    Dense (D.openComplement : Set X.space) := by
  apply dense_iff_inter_open.mpr
  intro O hO hne
  obtain ⟨x,hx⟩ := hne
  let c := Classical.choice (D.adapted x)
  let B : Set (Coordinates X) := c.chart.val.target ∩ c.chart.val.symm ⁻¹' O
  have hB : IsOpen B := c.chart.val.isOpen_inter_preimage_symm hO
  have hxB : c.chart.val x ∈ B := by
    exact ⟨c.chart.val.map_source c.contains,by simpa only [Set.mem_preimage,c.chart.val.left_inv c.contains] using hx⟩
  obtain ⟨z,hz,hzn⟩ := (nonzero_coordinates X.dimension).inter_open_nonempty B hB ⟨_,hxB⟩
  refine ⟨c.chart.val.symm z,hz.2,?_⟩
  intro hD
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hD
  obtain ⟨j,hj,hjz⟩ := (c.component_equation i _ (c.chart.val.map_target hz.1)).mp hi
  rw [c.chart.val.right_inv hz.1] at hjz
  exact hzn _ hjz

theorem inclusion {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    DenseRange D.inclusion := by
  have h : Set.range D.inclusion = (D.openComplement : Set X.space) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [DenseRange,h]
  exact complement D

theorem compactification {U : SmoothVariety} (C : GoodCompactification U) :
    DenseRange C.openEmbedding.analyticMap := by
  have h : Set.range C.openEmbedding.analyticMap =
      (C.divisor.analytic.openComplement : Set C.ambient.analytic.space) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      rw [C.inclusion_eq]
      exact (C.complementEquiv x).property
    · intro hy
      refine ⟨C.complementEquiv.symm ⟨y,hy⟩,?_⟩
      rw [C.inclusion_eq,C.complementEquiv.apply_symm_apply]
  rw [DenseRange,h]
  exact complement C.divisor.analytic

end CodexAIGC.SNCComplementDense
