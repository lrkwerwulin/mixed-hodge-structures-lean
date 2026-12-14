import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology
namespace CodexAIGC.AnalyticAtlasCompletion
open MixedHodge.PetersSteenbrink.Ch04
variable {T : TopCat} {n : ℕ}
abbrev E (n : ℕ) := Fin n → ℂ

def Compatible (base : Set (OpenPartialHomeomorph T (E n)))
    (e : OpenPartialHomeomorph T (E n)) : Prop :=
  ∀ g ∈ base,
    AnalyticOnNhd ℂ (fun z => g (e.symm z)) (e.target ∩ e.symm ⁻¹' g.source) ∧
    AnalyticOnNhd ℂ (fun z => e (g.symm z)) (g.target ∩ g.symm ⁻¹' e.source)

theorem base_compatible (base : Set (OpenPartialHomeomorph T (E n)))
    (ht : ∀ e ∈ base, ∀ f ∈ base,
      AnalyticOnNhd ℂ (fun z => f (e.symm z)) (e.target ∩ e.symm ⁻¹' f.source))
    (e : OpenPartialHomeomorph T (E n)) (he : e ∈ base) : Compatible base e :=
  fun g hg => ⟨ht e he g hg,ht g hg e he⟩

theorem transition (base : Set (OpenPartialHomeomorph T (E n)))
    (hc : ∀ y : T, ∃ g ∈ base, y ∈ g.source)
    (e f : OpenPartialHomeomorph T (E n)) (he : Compatible base e) (hf : Compatible base f) :
    AnalyticOnNhd ℂ (fun z => f (e.symm z)) (e.target ∩ e.symm ⁻¹' f.source) := by
  intro z hz
  obtain ⟨g,hg,hyg⟩ := hc (e.symm z)
  have ha : AnalyticAt ℂ (fun w => g (e.symm w)) z := (he g hg).1 z ⟨hz.1,hyg⟩
  have hb : AnalyticAt ℂ (fun w => f (g.symm w)) (g (e.symm z)) := by
    apply (hf g hg).2
    refine ⟨g.map_source hyg,?_⟩
    change g.symm (g (e.symm z)) ∈ f.source
    rw [g.left_inv hyg]
    exact hz.2
  have hh : AnalyticAt ℂ (fun w => f (g.symm (g (e.symm w)))) z :=
    AnalyticAt.comp (g := fun w : E n => f (g.symm w))
      (f := fun w : E n => g (e.symm w)) hb ha
  apply hh.congr
  filter_upwards [(e.isOpen_inter_preimage_symm g.open_source).mem_nhds ⟨hz.1,hyg⟩] with w hw
  exact congrArg f (g.left_inv hw.2)

def manifold (T : TopCat) (n : ℕ) [T2Space T] [SecondCountableTopology T]
    (base : Set (OpenPartialHomeomorph T (E n)))
    (hc : ∀ y : T, ∃ g ∈ base, y ∈ g.source)
    (ht : ∀ e ∈ base, ∀ f ∈ base,
      AnalyticOnNhd ℂ (fun z => f (e.symm z)) (e.target ∩ e.symm ⁻¹' f.source)) :
    AnalyticManifold where
  space := T
  dimension := n
  hausdorff := inferInstance
  secondCountable := inferInstance
  atlas := {e | Compatible base e}
  covers y := by
    obtain ⟨g,hg,hy⟩ := hc y
    exact ⟨g,base_compatible base ht g hg,hy⟩
  analytic_transition e he f hf := transition base hc e f he hf
  maximal := by
    intro e he g hg
    exact he g (base_compatible base ht g hg)

end CodexAIGC.AnalyticAtlasCompletion
