import CodexAIGCLocallyFiniteShrunkCoverLabels
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.ShrinkingLemma

/-! Genuine locally finite closure-shrinking of an arbitrary open cover.
No locally finite refinement or shrinking is supplied as output data. -/
noncomputable section
open Set TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {X J : Type} [TopologicalSpace X] [ParacompactSpace X] [NormalSpace X]

lemma openCover_locallyFinite_closure_shrink (U : J → Opens X)
    (hcover : ∀ x : X, ∃ j, x ∈ U j) :
    ∃ V : J → Opens X, (∀ x : X, ∃ j, x ∈ V j) ∧
      LocallyFinite (fun j => (V j : Set X)) ∧
      ∀ j, closure (V j : Set X) ⊆ U j := by
  have hU : ⋃ j, (U j : Set X) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact hcover x
  obtain ⟨A, hAo, hAc, hAf, hAU⟩ :=
    precise_refinement (fun j => (U j : Set X)) (fun j => (U j).isOpen) hU
  obtain ⟨B, hBc, hBo, hBA⟩ := exists_iUnion_eq_closure_subset hAo
    hAf.point_finite hAc
  refine ⟨fun j => ⟨B j, hBo j⟩, ?_, ?_, fun j => (hBA j).trans (hAU j)⟩
  · intro x
    have hx : x ∈ ⋃ j, B j := by rw [hBc]; trivial
    exact mem_iUnion.mp hx
  · exact hAf.subset fun j => (subset_closure : B j ⊆ closure (B j)).trans (hBA j)

end CodexAIGC.MixedHodge.SmoothSingular
