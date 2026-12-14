import CodexAIGCAnalyticAtlasCompletion

noncomputable section
set_option autoImplicit false

open Filter TopologicalSpace Topology
open scoped Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.AnalyticAtlasCompletion

namespace CodexAIGC.TorusAnalyticAtlas

abbrev Coordinates := Fin 2 → ℂ

def torusOpen : Opens Coordinates :=
  ⟨{z | z 0 ≠ 0 ∧ z 1 ≠ 0},
    (isClosed_eq (continuous_apply 0) continuous_const).isOpen_compl.inter
      (isClosed_eq (continuous_apply 1) continuous_const).isOpen_compl⟩

abbrev Torus := ↥torusOpen

private theorem torusNonempty : Nonempty Torus :=
  ⟨⟨fun _ => 1, by change (1 : ℂ) ≠ 0 ∧ (1 : ℂ) ≠ 0; exact ⟨one_ne_zero, one_ne_zero⟩⟩⟩

def chart : OpenPartialHomeomorph (TopCat.of Torus) Coordinates :=
  torusOpen.openPartialHomeomorphSubtypeCoe torusNonempty

private theorem covers (z : TopCat.of Torus) :
    ∃ e ∈ ({chart} : Set (OpenPartialHomeomorph (TopCat.of Torus) Coordinates)), z ∈ e.source := by
  exact ⟨chart, rfl, by simp [chart]⟩

private theorem transition
    (e f : OpenPartialHomeomorph (TopCat.of Torus) Coordinates)
    (he : e ∈ ({chart} : Set (OpenPartialHomeomorph (TopCat.of Torus) Coordinates)))
    (hf : f ∈ ({chart} : Set (OpenPartialHomeomorph (TopCat.of Torus) Coordinates))) :
    AnalyticOnNhd ℂ (fun z => f (e.symm z)) (e.target ∩ e.symm ⁻¹' f.source) := by
  have he' : e = chart := he
  have hf' : f = chart := hf
  subst e
  subst f
  intro z hz
  apply analyticAt_id.congr
  filter_upwards [chart.open_target.mem_nhds hz.1] with w hw
  exact (chart.right_inv hw).symm

/-- The open complex torus with the completed holomorphic atlas. -/
def manifold : AnalyticManifold :=
  AnalyticAtlasCompletion.manifold (TopCat.of Torus) 2 {chart} covers
    (fun e he f hf => transition e f he hf)

theorem analyticAt_coordinates_in_chart (e : Chart manifold) {z : Coordinates}
    (hz : z ∈ e.val.target) : AnalyticAt ℂ (fun w => (e.val.symm w).val) z := by
  have he : Compatible {chart} e.val := e.property
  exact (he chart rfl).1 z ⟨hz, by simp [chart]⟩

#print axioms manifold
#print axioms analyticAt_coordinates_in_chart

end CodexAIGC.TorusAnalyticAtlas
