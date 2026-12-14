import CodexAIGCLogarithmicCoordinateNormalization
import CodexAIGCSimplePoleFromNumerators
import CodexAIGCScaledLogJacobian
import CodexAIGCHolomorphicPullbackCalculus

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter TopologicalSpace
open scoped Topology
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.LogarithmicPullbackSections

open MixedHodge.PetersSteenbrink.Ch04 StacksLogLocalGenerationProbe ComplexAnalysis
open ChartDomainFromOpen CoordinatePoleIdentity

variable {X Y : AnalyticManifold} (DX : SimpleNormalCrossingDivisor X)
  (DY : SimpleNormalCrossingDivisor Y) (f : X.space ⟶ Y.space)
  (hf : IsHolomorphicMap X Y f) (hboundary : f ⁻¹' DY.support ⊆ DX.support)
  (O : Opens Y.space)

abbrev sourceOpen := Opens.comap f.hom O

include hboundary in
theorem source_le :
    sourceOpen f O ⊓ DX.openComplement ≤ Opens.comap f.hom (O ⊓ DY.openComplement) :=
  fun _ hy => ⟨hy.1, fun hz => hy.2 (hboundary hz)⟩

def pullback (p : ℕ) :
    HolomorphicForm Y (O ⊓ DY.openComplement) p →ₗ[ℂ]
      HolomorphicForm X (sourceOpen f O ⊓ DX.openComplement) p :=
  (formRestrict X (source_le DX DY f hboundary O) p).comp
    (HolomorphicPullbackForms.linear f hf (O ⊓ DY.openComplement) p)

theorem pullback_at {p : ℕ} (a : HolomorphicForm Y (O ⊓ DY.openComplement) p)
    (e : Chart X) (g : Chart Y) (x : X.space) (hx : x ∈ sourceOpen f O)
    (hxc : x ∈ DX.openComplement) (he : x ∈ e.val.source) (hg : f x ∈ g.val.source)
    (v : Fin p → Coordinates X) :
    (pullback DX DY f hf hboundary O p a).val e (e.val x) v =
      a.val g (g.val (f x))
        (fun j => fderiv ℂ (fun z => g.val (f (e.val.symm z))) (e.val x) (v j)) := by
  let W := sourceOpen f O ⊓ DX.openComplement
  have hz := coordinate_mem e W ⟨x, hx, hxc⟩ he
  change (if e.val x ∈ chartDomain X W e then
    (HolomorphicPullbackForms.linear f hf (O ⊓ DY.openComplement) p a).val e (e.val x) else 0) v = _
  rw [if_pos hz]
  exact HolomorphicPullbackForms.linear_law f hf (O ⊓ DY.openComplement) p a e g x
    (source_le DX DY f hboundary O (show x ∈ W from ⟨hx,hxc⟩)) he hg v

theorem pullback_simplePole {p : ℕ} (a : LogarithmicForm DY O p) :
    HasSimplePole DX (sourceOpen f O) p (pullback DX DY f hf hboundary O p a.val) := by
  apply SimplePoleFromNumerators.simplePole
  intro x hx
  obtain ⟨c⟩ := DX.adapted x
  obtain ⟨g⟩ := DY.adapted (f x)
  let S := branches c
  let T := branches g
  let x₀ := c.chart.val x
  let φ : Coordinates X → Coordinates Y := fun z => g.chart.val (f (c.chart.val.symm z))
  have hφx : φ x₀ = g.chart.val (f x) := by
    change g.chart.val (f (c.chart.val.symm (c.chart.val x))) = _
    rw [c.chart.val.left_inv c.contains]
  have hPatch (z : Coordinates X) :
      z ∈ c.chart.val.target ∩ c.chart.val.symm ⁻¹' (f ⁻¹' g.chart.val.source) →
      f (c.chart.val.symm z) ∈ g.chart.val.source := fun hz => hz.2
  have hxPatch : x₀ ∈ c.chart.val.target ∩ c.chart.val.symm ⁻¹' (f ⁻¹' g.chart.val.source) := by
    refine ⟨c.chart.val.map_source c.contains, ?_⟩
    change f (c.chart.val.symm (c.chart.val x)) ∈ g.chart.val.source
    rw [c.chart.val.left_inv c.contains]
    exact g.contains
  have hPatchNear := (c.chart.val.isOpen_inter_preimage_symm
    (g.chart.val.open_source.preimage f.hom.continuous)).mem_nhds hxPatch
  have hφ : AnalyticAt ℂ φ x₀ := hf c.chart g.chart x₀ ⟨hxPatch.1, hPatch _ hxPatch⟩
  have hzero (i : Fin Y.dimension) (hi : i ∈ T) :
      ∀ᶠ z in 𝓝 x₀, φ z i = 0 → ∃ j ∈ S, z j = 0 := by
    filter_upwards [hPatchNear] with z hz hzi
    obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hi
    let y := c.chart.val.symm z
    have hy := c.chart.val.map_target hz.1
    have hyG := hPatch z hz
    have hys : f y ∈ DY.support := Set.mem_iUnion.mpr ⟨g.label i',
      (g.component_equation (g.label i') (f y) hyG).2 ⟨i', rfl, hzi⟩⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hboundary hys)
    obtain ⟨j', _, hj'⟩ := (c.component_equation j y hy).1 hj
    refine ⟨Fin.castLE c.branches_le j', Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩, ?_⟩
    change c.chart.val (c.chart.val.symm z) (Fin.castLE c.branches_le j') = 0 at hj'
    simpa only [c.chart.val.right_inv hz.1] using hj'
  have hnontriv (i : Fin Y.dimension) (hi : i ∈ T) :
      ¬ ∀ᶠ z in 𝓝 x₀, φ z i = 0 := by
    intro he
    have hd := mem_closure_iff_frequently.mp (CoordinateProductDense.nonzero_product S x₀)
    obtain ⟨z, hzn, hzi⟩ := (hd.and_eventually (he.mp (hzero i hi))).exists
    exact hzn (Finset.prod_eq_zero_iff.mpr hzi)
  obtain ⟨L, hLA, hLE⟩ := exists_analytic_scaled_log_jacobian S T hφ hnontriv hzero
  obtain ⟨B, hBA, hBE⟩ := LogarithmicCoordinateNormalization.exists_analytic_normalized_form DY O p a
    (show f x ∈ O from hx) g
  have hBφ : AnalyticAt ℂ B (φ x₀) := hφx.symm ▸ hBA
  let C (z : Coordinates X) : Alt X p := (B (φ z)).compContinuousLinearMap (L z)
  have hCA : AnalyticAt ℂ C x₀ :=
    AnalyticAlternatingPullback.analyticAt p (AnalyticAt.comp (g := B) (f := φ) hBφ hφ) hLA
  have hDomain := SimplePoleFixedChartProbe.nonzero_domain DX (sourceOpen f O) x hx c
  have hZE : ∀ᶠ z in 𝓝 x₀, ∀ i ∈ T, φ z i = 0 → ∃ j ∈ S, z j = 0 :=
    T.eventually_all.mpr hzero
  have hBG := hφ.continuousAt.tendsto.eventually (hφx.symm ▸ hBE)
  have hCE : ∀ᶠ z in 𝓝 x₀, product S z ≠ 0 → ∀ v : Fin p → Coordinates X,
      C z v = (pullback DX DY f hf hboundary O p a.val).val c.chart z
        (fun j => logCoordinateScaling S z (v j)) := by
    filter_upwards [hLE, hZE, hBG, hPatchNear, hDomain] with z hL hZ hBz hz hDz hn v
    have hT (i : Fin Y.dimension) (hi : i ∈ T) : φ z i ≠ 0 :=
      fun h => hn (Finset.prod_eq_zero_iff.mpr (hZ i hi h))
    have hPT : product T (φ z) ≠ 0 := Finset.prod_ne_zero_iff.mpr hT
    have hneq : localEquation c z ≠ 0 := by simpa only [S, product_branches] using hn
    let y := c.chart.val.symm z
    have hy := c.chart.val.map_target hz.1
    have hyD := interior_subset (hDz hneq).2
    have hEq : c.chart.val y = z := c.chart.val.right_inv hz.1
    have hPB := pullback_at DX DY f hf hboundary O a.val c.chart g.chart y hyD.1 hyD.2 hy
      (hPatch z hz) (fun j => logCoordinateScaling S z (v j))
    rw [hEq] at hPB
    change B (φ z) (fun j => L z (v j)) = _
    rw [hBz hPT, hPB]
    congr 1
    funext j i
    rw [logCoordinateScaling_apply, hL hT (v j) i]
    by_cases hi : i ∈ T
    · rw [if_pos hi, if_pos hi, ← mul_assoc, mul_inv_cancel₀ (hT i hi), one_mul]
    · rw [if_neg hi, if_neg hi, one_mul, one_mul]
  obtain ⟨N, hNA, hNE⟩ := exists_analytic_pole_of_scaled_alternating S hCA hCE
  refine ⟨c, N, hNA, ?_⟩
  filter_upwards [hNE] with z hN hz
  have hzn := (SimplePoleFixedChartProbe.equation_ne_iff DX c z hz.1).2
    (interior_subset hz.2).2
  have h' : product S z ≠ 0 := by simpa only [S, product_branches] using hzn
  simpa only [S, product_branches] using hN h'

#print axioms pullback_simplePole
#print axioms pullback_at

end CodexAIGC.LogarithmicPullbackSections
