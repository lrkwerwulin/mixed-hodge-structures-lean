import CodexAIGCCompactRegularZeroSetRetraction
import CodexAIGCImmersionRegularZeroSet
import CodexAIGCAnalyticRealAtlas
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-! Compactness, the actual smooth atlas, and the existing Whitney embedding
give an actual Euclidean neighbourhood retraction. No projectivity, finite CW,
or cohomological finiteness premise is added to an analytic manifold.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open Set Topology Function
open scoped Manifold ContDiff

namespace CodexAIGC.CompactAnalyticNeighborhoodRetract

variable {F E M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold (𝓘(ℝ, F)) ∞ M]

theorem range_locally_regularZeroSet {e : M → E}
    (he : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, E)) ∞ e) (hemb : Topology.IsEmbedding e)
    (hinj : ∀ x : M, Injective (mfderiv (𝓘(ℝ, F)) (𝓘(ℝ, E)) e x)) :
    ∀ p ∈ range e, ∃ V : Set E, IsOpen V ∧ p ∈ V ∧
      ∃ (m : ℕ) (g : E → EuclideanSpace ℝ (Fin m)), ContDiffOn ℝ 2 g V ∧
        (∀ x ∈ V, Surjective (fderiv ℝ g x)) ∧ range e ∩ V = {x ∈ V | g x = 0} := by
  rintro _ ⟨x, rfl⟩
  let c := chartAt F x
  let ψ : F → E := e ∘ c.symm
  have hcsmooth : ContMDiffOn (𝓘(ℝ, F)) (𝓘(ℝ, F)) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, F)) x)
  have hψ : ContDiffOn ℝ 2 ψ c.target :=
    (he.comp_contMDiffOn hcsmooth).contDiffOn.of_le
      (by
        change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
        exact WithTop.coe_le_coe.mpr le_top)
  have hcemb : Topology.IsEmbedding (fun z : c.target => c.symm z) := by
    exact Topology.IsEmbedding.subtypeVal.comp c.symm.toHomeomorphSourceTarget.isEmbedding
  have hψind : Topology.IsInducing (fun z : c.target => ψ z) :=
    hemb.isInducing.comp hcemb.isInducing
  have hcder : c.MDifferentiable (𝓘(ℝ, F)) (𝓘(ℝ, F)) :=
    mdifferentiable_chart (I := 𝓘(ℝ, F)) x
  have hψinj : ∀ z ∈ c.target, Injective (fderiv ℝ ψ z) := by
    intro z hz
    have hcomp := mfderiv_comp z
      (he.mdifferentiableAt (by simp)) (hcder.symm.mdifferentiableAt hz)
    rw [mfderiv_eq_fderiv] at hcomp
    rw [show fderiv ℝ ψ z =
      (mfderiv (𝓘(ℝ, F)) (𝓘(ℝ, E)) e (c.symm z)).comp
        (mfderiv (𝓘(ℝ, F)) (𝓘(ℝ, F)) c.symm z) from hcomp]
    exact (hinj (c.symm z)).comp (hcder.symm.mfderiv_injective hz)
  obtain ⟨U, hU, hcU⟩ := hemb.isInducing.image_eq_isOpen_inter_range c.open_source
  have hKU : range e ∩ U = ψ '' c.target := by
    rw [inter_comm, ← hcU]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨c z, c.map_source hz, congrArg e (c.left_inv hz)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨c.symm z, c.symm.map_source hz, rfl⟩
  apply ImmersionRegularZeroSet.exists_inter_eq_regularZeroSet_of_inter_eq_image
    (by norm_num : (1 : WithTop ℕ∞) ≤ 2) c.open_target hψ hψind hψinj hU hKU
  exact ⟨c x, c.map_source (mem_chart_source F x),
    congrArg e (c.left_inv (mem_chart_source F x))⟩

open MixedHodge.PetersSteenbrink.Ch04

theorem analytic_compact_neighborhoodRetraction (X : AnalyticManifold)
    [CompactSpace X.space] :
    ∃ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K ∧
      Nonempty (X.space ≃ₜ K) ∧
      ∃ (T : Set (EuclideanSpace ℝ (Fin n))) (_ : IsOpen T)
        (hKT : K ⊆ T) (r : C(T, K)), ∀ x : K, r (Set.inclusion hKT x) = x := by
  letI := AnalyticRealAtlas.atlasChartedSpace X
  letI := AnalyticRealAtlas.atlasRealManifold X
  obtain ⟨n, e, he, hemb, hinj⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, Coordinates X)) (M := X.space)
  have hK : IsCompact (range e) := isCompact_range hemb.continuous
  obtain ⟨T, hT, hKT, r, hr⟩ :=
    CompactRegularZeroSet.IsCompact.exists_isOpen_retraction_of_regularZeroSet hK
      (range_locally_regularZeroSet he hemb.isEmbedding hinj)
  exact ⟨n, range e, hK, ⟨hemb.isEmbedding.toHomeomorph⟩, T, hT, hKT, r, hr⟩

end CodexAIGC.CompactAnalyticNeighborhoodRetract

#print axioms CodexAIGC.CompactAnalyticNeighborhoodRetract.range_locally_regularZeroSet
#print axioms CodexAIGC.CompactAnalyticNeighborhoodRetract.analytic_compact_neighborhoodRetraction
#print axioms exists_embedding_euclidean_of_compact
#print axioms CodexAIGC.AnalyticRealAtlas.atlasRealManifold
