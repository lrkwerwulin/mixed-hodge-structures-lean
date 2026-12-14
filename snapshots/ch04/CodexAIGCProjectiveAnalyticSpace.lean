import CodexAIGCAnalyticAtlasCompletion
import CodexAIGCProjectiveLineAnalytic
import CodexAIGCProjectiveLineSeparated

noncomputable section
set_option autoImplicit false

open Set Topology
open scoped CodexAIGC.ProjectiveLineCoordinates

namespace CodexAIGC.ProjectiveAnalyticSpace

open MixedHodge.PetersSteenbrink.Ch04 ProjectiveLineCoordinates

variable {n : ℕ}

def affineInclusion (i : Fin (n+1)) (z : Fin n → ℂ) : Line ℂ n := (line i z).val

theorem affineInclusion_isOpenEmbedding (i : Fin (n+1)) : IsOpenEmbedding (affineInclusion i) :=
  (isOpen_chartSource (K := ℂ) i).isOpenEmbedding_subtypeVal.comp (homeomorph (K := ℂ) i).symm.isOpenEmbedding

theorem affineInclusion_range (i : Fin (n+1)) : range (affineInclusion i) = chartSource (K := ℂ) i := by
  ext L
  constructor
  · rintro ⟨z, rfl⟩
    exact (line i z).property
  · intro hL
    exact ⟨coordinates i ⟨L, hL⟩, congrArg Subtype.val (line_coordinates i ⟨L, hL⟩)⟩

def rawChart (i : Fin (n+1)) : OpenPartialHomeomorph (Line ℂ n) (Fin n → ℂ) :=
  ((affineInclusion_isOpenEmbedding i).toOpenPartialHomeomorph (affineInclusion i)).symm

@[simp] theorem rawChart_source (i : Fin (n+1)) : (rawChart i).source = chartSource (K := ℂ) i := by
  simp only [rawChart, OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    affineInclusion_range]

@[simp] theorem rawChart_target (i : Fin (n+1)) : (rawChart i).target = univ := rfl

@[simp] theorem rawChart_symm_apply (i : Fin (n+1)) (z : Fin n → ℂ) :
    (rawChart i).symm z = affineInclusion i z := rfl

theorem rawChart_apply (i : Fin (n+1)) (L : Line ℂ n) (hL : L ∈ chartSource (K := ℂ) i) :
    rawChart i L = coordinates i ⟨L, hL⟩ := by
  let z := coordinates i ⟨L, hL⟩
  have h : affineInclusion i z = L := congrArg Subtype.val (line_coordinates i ⟨L, hL⟩)
  change rawChart i L = z
  rw [← h]
  exact (affineInclusion_isOpenEmbedding i).toOpenPartialHomeomorph_left_inv (affineInclusion i)

theorem affineInclusion_mem_source (i k : Fin (n+1)) (z : Fin n → ℂ) :
    affineInclusion i z ∈ chartSource (K := ℂ) k ↔ representative i z k ≠ 0 := by
  have hn : representative i z ≠ 0 := by
    intro h
    have hi : representative i z i = 0 := congrFun h i
    simp at hi
  exact spanLine_mem_source k ⟨representative i z, hn⟩

theorem rawTransition (i k : Fin (n+1)) :
    AnalyticOnNhd ℂ (fun z => rawChart k ((rawChart i).symm z))
      ((rawChart i).target ∩ (rawChart i).symm ⁻¹' (rawChart k).source) := by
  let U := (rawChart i).target ∩ (rawChart i).symm ⁻¹' (rawChart k).source
  have hU : IsOpen U := (rawChart i).isOpen_inter_preimage_symm (rawChart k).open_source
  have hmem (z : Fin n → ℂ) (hz : z ∈ U) : affineInclusion i z ∈ chartSource (K := ℂ) k := by
    have h := hz.2
    change (rawChart i).symm z ∈ (rawChart k).source at h
    simpa only [rawChart_symm_apply, rawChart_source] using h
  intro z hz
  have hden := (affineInclusion_mem_source i k z).1 (hmem z hz)
  apply (transition_analytic i k z hden).congr
  filter_upwards [hU.mem_nhds hz] with w hw
  rw [rawChart_symm_apply, rawChart_apply k _ (hmem w hw)]
  exact transition_coordinates i k w ((affineInclusion_mem_source i k w).1 (hmem w hw))

private theorem secondCountable_line (n : ℕ) : SecondCountableTopology (Line ℂ n) := by
  haveI (i : Fin (n+1)) : SecondCountableTopology (chartSource (K := ℂ) i) :=
    (homeomorph (K := ℂ) i).isEmbedding.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (isOpen_chartSource (K := ℂ))
  apply eq_univ_of_forall
  intro L
  obtain ⟨i, hi⟩ := chartSource_covers L
  exact mem_iUnion.2 ⟨i, hi⟩

def space (n : ℕ) : TopCat := TopCat.of (Line ℂ n)

private def basisCharts (n : ℕ) : Set (OpenPartialHomeomorph (space n) (Fin n → ℂ)) :=
  range rawChart

private theorem basisCovers (n : ℕ) (L : space n) :
    ∃ e ∈ basisCharts n, L ∈ e.source := by
  obtain ⟨i, hi⟩ := chartSource_covers L
  exact ⟨rawChart i, mem_range_self i, (rawChart_source i).symm ▸ hi⟩

private theorem basisTransition (n : ℕ) (e : OpenPartialHomeomorph (space n) (Fin n → ℂ))
    (he : e ∈ basisCharts n) (f : OpenPartialHomeomorph (space n) (Fin n → ℂ))
    (hf : f ∈ basisCharts n) : AnalyticOnNhd ℂ (fun z => f (e.symm z)) (e.target ∩ e.symm ⁻¹' f.source) := by
  obtain ⟨i, rfl⟩ := he
  obtain ⟨k, rfl⟩ := hf
  exact rawTransition i k

/-- The existing chapter manifold, obtained by completing the standard
affine atlas on the complex lines. -/
def manifold (n : ℕ) : AnalyticManifold := by
  haveI : T2Space (space n) := t2Space_line
  haveI : SecondCountableTopology (space n) := secondCountable_line n
  exact AnalyticAtlasCompletion.manifold (space n) n (basisCharts n) (basisCovers n) (basisTransition n)

def chart (i : Fin (n+1)) : Chart (manifold n) :=
  ⟨rawChart i, AnalyticAtlasCompletion.base_compatible (basisCharts n) (basisTransition n)
    (rawChart i) (mem_range_self i)⟩

theorem chart_source (i : Fin (n+1)) : (chart i).val.source = chartSource (K := ℂ) i :=
  rawChart_source i

theorem chart_coordinates (i : Fin (n+1)) (L : Line ℂ n) (hL : L ∈ (chart i).val.source)
    {v : Fin (n+1) → ℂ} (hv : v ∈ L.val) (hi : v i ≠ 0) (j : Fin n) :
    (chart i).val L j = v (i.succAbove j) / v i := by
  have hS : L ∈ chartSource (K := ℂ) i := chart_source i ▸ hL
  change rawChart i L j = _
  rw [rawChart_apply i L hS]
  exact coordinates_ratio i ⟨L, hS⟩ hv hi j

end CodexAIGC.ProjectiveAnalyticSpace
