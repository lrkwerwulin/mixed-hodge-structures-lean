import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Sets.Opens

/-! A closure-shrunk locally finite family has only finitely many labels
near a point, and every such label's original open set contains that point. -/
noncomputable section
open Set TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {X J : Type} [TopologicalSpace X]

lemma locallyFinite_shrunk_labels (U V : J → Set X)
    (hV : LocallyFinite V) (hcl : ∀ j, closure (V j) ⊆ U j) (x : X) :
    ∃ W : Opens X, x ∈ W ∧ ∃ F : Set J, F.Finite ∧
      ∀ y ∈ W, ∀ j, y ∈ V j → j ∈ F ∧ x ∈ U j := by
  classical
  let bad : J → Set X := fun j => if x ∈ U j then ∅ else closure (V j)
  have hb : LocallyFinite bad := hV.closure.subset fun j => by
    dsimp [bad]
    split_ifs <;> simp
  have hclosed : IsClosed (⋃ j, bad j) := hb.isClosed_iUnion fun j => by
    dsimp [bad]
    split_ifs <;> simp
  have hx : x ∉ ⋃ j, bad j := by
    intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases hu : x ∈ U j
    · simp [bad, hu] at hj
    · exact hu (hcl j (by simpa [bad, hu] using hj))
  obtain ⟨N, hNx, hNF⟩ := hV x
  obtain ⟨O, hON, hOo, hxO⟩ := mem_nhds_iff.mp hNx
  refine ⟨⟨O ∩ (⋃ j, bad j)ᶜ, hOo.inter hclosed.isOpen_compl⟩,
    ⟨hxO, hx⟩, {j | (V j ∩ N).Nonempty}, hNF, ?_⟩
  intro y hy j hyj
  refine ⟨⟨y, hyj, hON hy.1⟩, ?_⟩
  by_contra hux
  apply hy.2
  apply mem_iUnion.mpr
  exact ⟨j, by simpa [bad, hux] using (subset_closure hyj)⟩

end CodexAIGC.MixedHodge.SmoothSingular
