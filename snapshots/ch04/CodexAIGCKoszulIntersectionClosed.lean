import CodexAIGCPetersSteenbrinkCh04Sec02Geometry
import Mathlib.Topology.LocallyConstant.Algebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Topology

namespace CodexAIGC.KoszulIntersectionClosed

open MixedHodge.PetersSteenbrink.Ch04

theorem closedMap {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (q : ℕ) :
    IsClosedMap (multipleIntersectionMap D q).hom := by
  intro S hs
  let A (I : IntersectionIndex D q) : Set (intersectionSpace D I.val) := (fun y : intersectionSpace D I.val => (⟨I,y⟩ : multipleIntersectionSpace D q)) ⁻¹' S
  have hc (I : IntersectionIndex D q) :
      IsClosed (Subtype.val '' A I) :=
    (intersectionSet_closed D I.val).isClosedEmbedding_subtypeVal.isClosedMap _
      (hs.preimage continuous_sigmaMk)
  have h : (multipleIntersectionMap D q).hom '' S = ⋃ I : IntersectionIndex D q, Subtype.val '' A I := by
    ext x
    constructor
    · rintro ⟨⟨I, y⟩, hy, rfl⟩
      exact Set.mem_iUnion.mpr ⟨I, y, hy, rfl⟩
    · intro hx
      obtain ⟨I, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨⟨I, y⟩, hy, rfl⟩
  rw [h]
  exact isClosed_iUnion_of_finite hc

/-- If a section vanishes on the fibre of a closed map, it vanishes after
shrinking its original open neighborhood. -/
theorem shrink {X A : TopCat} (f : A ⟶ X) (hf : IsClosedMap f.hom)
    (U : Opens X) (x : X) (hx : x ∈ U)
    (s : LocallyConstant ((Opens.map f).obj U) ℚ)
    (hs : ∀ z : A, ∀ hz : f z = x, s ⟨z, by change f z ∈ U; rw [hz]; exact hx⟩ = 0) :
    ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧
      ∀ y : (Opens.map f).obj V, s ⟨y.val, h y.property⟩ = 0 := by
  let W : Set A := Subtype.val '' {z : (Opens.map f).obj U | s z = 0}
  have hw : IsOpen W := ((Opens.map f).obj U).isOpen.isOpenMap_subtype_val _
    (s.isLocallyConstant.isOpen_fiber 0)
  let V : Opens X := U ⊓ ⟨(f.hom '' Wᶜ)ᶜ, (hf _ hw.isClosed_compl).isOpen_compl⟩
  refine ⟨V, inf_le_left, ⟨hx, ?_⟩, ?_⟩
  · rintro ⟨y, hy, hxy⟩
    have hmem : y ∈ (Opens.map f).obj U := by
      change f y ∈ U
      rw [show f y = x from hxy]
      exact hx
    exact hy ⟨⟨y, hmem⟩, hs y hxy, rfl⟩
  · intro y
    have hp : y.val ∈ W := by
      by_contra h
      exact y.property.2 ⟨y.val, h, rfl⟩
    obtain ⟨z, hz, he⟩ := hp
    change s z = 0 at hz
    have he' : (⟨y.val, (show V ≤ U from inf_le_left) y.property⟩ :
        (Opens.map f).obj U) = z := Subtype.ext he.symm
    rw [he']
    exact hz

#print axioms closedMap
#print axioms shrink

end CodexAIGC.KoszulIntersectionClosed

