import CodexAIGCVoisinCh03ProjectiveCharts
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The natural topology and genuine complex manifold structure on
the projective quotient, constructed from its affine coordinate charts.
Transition functions are the actual homogeneous-coordinate quotients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Manifold

namespace CodexAIGC.Voisin.Ch03

theorem affineProjectiveVector_contDiff {n : ℕ} (i : Fin (n+1)) :
    ContDiff ℂ ∞ (affineProjectiveVector i) := by
  apply contDiff_pi.mpr
  intro j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
  · simpa only [affineProjectiveVector_coordinate] using
      (contDiff_const : ContDiff ℂ ∞ (fun _ : Fin n → ℂ => (1 : ℂ)))
  · simpa only [affineProjectiveVector,Fin.insertNth_apply_succAbove] using
      (contDiff_apply ℂ ℂ k : ContDiff ℂ ∞ (fun z : Fin n → ℂ => z k))

theorem projective_transition_isOpen {n : ℕ} (i j : Fin (n+1)) :
    IsOpen ((projectiveChart i).symm.trans (projectiveChart j)).source := by
  rw [projective_transition_source]
  exact (isClosed_eq ((continuous_apply j).comp (affineProjectiveVector_contDiff i).continuous)
    continuous_const).isOpen_compl

theorem projective_transition_contDiff {n : ℕ} (i j : Fin (n+1)) :
    ContDiffOn ℂ ∞ ((projectiveChart i).symm.trans (projectiveChart j))
      ((projectiveChart i).symm.trans (projectiveChart j)).source := by
  rw [projective_transition_source]
  apply contDiffOn_pi.mpr
  intro k
  have hden : ContDiffOn ℂ ∞ (fun z : Fin n → ℂ => affineProjectiveVector i z j)
      {z | affineProjectiveVector i z j ≠ 0} :=
    ((ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).contDiff.comp
      (affineProjectiveVector_contDiff i)).contDiffOn
  have hnum : ContDiffOn ℂ ∞
      (fun z : Fin n → ℂ => affineProjectiveVector i z (j.succAbove k))
      {z | affineProjectiveVector i z j ≠ 0} :=
    ((ContinuousLinearMap.proj (j.succAbove k) : (Fin (n+1) → ℂ) →L[ℂ] ℂ).contDiff.comp
      (affineProjectiveVector_contDiff i)).contDiffOn
  have hc := (hden.inv fun _ hz => hz).mul hnum
  exact hc.congr (fun z _ => projective_transition_apply i j z k)

def complexProjectiveCore (n : ℕ) : ChartedSpaceCore (Fin n → ℂ) (ComplexProjectiveSpace n) where
  atlas := range (projectiveChart (n := n))
  chartAt p := projectiveChart (Classical.choose (projectiveChartSource_cover p))
  mem_chart_source p := Classical.choose_spec (projectiveChartSource_cover p)
  chart_mem_atlas p := mem_range_self _
  open_source := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact projective_transition_isOpen i j
  continuousOn_toFun := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact (projective_transition_contDiff i j).continuousOn

instance complexProjectiveTopology (n : ℕ) : TopologicalSpace (ComplexProjectiveSpace n) :=
  (complexProjectiveCore n).toTopologicalSpace

instance complexProjectiveChartedSpace (n : ℕ) : ChartedSpace (Fin n → ℂ) (ComplexProjectiveSpace n) :=
  (complexProjectiveCore n).toChartedSpace

def projectiveChartHomeomorph {n : ℕ} (i : Fin (n+1)) :
    OpenPartialHomeomorph (ComplexProjectiveSpace n) (Fin n → ℂ) :=
  (complexProjectiveCore n).openPartialHomeomorph (projectiveChart i) (mem_range_self _)

theorem projectiveChartHomeomorph_mem_atlas {n : ℕ} (i : Fin (n+1)) :
    projectiveChartHomeomorph i ∈ atlas (Fin n → ℂ) (ComplexProjectiveSpace n) := by
  change projectiveChartHomeomorph i ∈
    ⋃ (e : PartialEquiv (ComplexProjectiveSpace n) (Fin n → ℂ))
      (he : e ∈ (complexProjectiveCore n).atlas),
      {(complexProjectiveCore n).openPartialHomeomorph e he}
  simp only [mem_iUnion,mem_singleton_iff]
  exact ⟨projectiveChart i,mem_range_self _,rfl⟩

instance complexProjectiveIsManifold (n : ℕ) :
    IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ (ComplexProjectiveSpace n) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ ⋃ (a : PartialEquiv (ComplexProjectiveSpace n) (Fin n → ℂ))
    (ha : a ∈ (complexProjectiveCore n).atlas),
    {(complexProjectiveCore n).openPartialHomeomorph a ha} at he
  change e' ∈ ⋃ (a : PartialEquiv (ComplexProjectiveSpace n) (Fin n → ℂ))
    (ha : a ∈ (complexProjectiveCore n).atlas),
    {(complexProjectiveCore n).openPartialHomeomorph a ha} at he'
  simp only [mem_iUnion,mem_singleton_iff] at he he'
  rcases he with ⟨a,⟨i,rfl⟩,rfl⟩
  rcases he' with ⟨b,⟨j,rfl⟩,rfl⟩
  simp only [Function.comp_def, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    id_eq,preimage_id,range_id,inter_univ]
  change ContDiffOn ℂ ∞ (fun z => projectiveChartFunction j (projectiveChartInverse i z))
    ((projectiveChart i).symm.trans (projectiveChart j)).source
  exact projective_transition_contDiff i j

end CodexAIGC.Voisin.Ch03
