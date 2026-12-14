import CodexAIGCSNCComplementConnected
import CodexAIGCConstantSheafConnectedPushforward

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopologicalSpace Topology

namespace CodexAIGC.SNCComplementConstantSheaf
open MixedHodge.PetersSteenbrink.Ch04

theorem unit_isIso (R : Type) [CommRing R] {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    IsIso (CoefficientContinuousCore.sheafUnit R D.inclusion) := by
  apply ConstantSheafConnectedPushforward.unit_isIso
  intro x V hx
  obtain ⟨W, hxW, hWV, hW⟩ := SNCComplementConnected.neighborhoods D x V hx
  refine ⟨W, hxW, hWV, ?_⟩
  let s : Set D.openComplement := (Opens.comap D.inclusion.hom W : Set (TopCat.of D.openComplement))
  change IsConnected s
  have he : Subtype.val '' s = ((W ⊓ D.openComplement : Opens X.space) : Set X.space) := by
    ext y
    change (∃ x : D.openComplement, x.val ∈ W ∧ x.val = y) ↔ y ∈ W ∧ y ∈ D.openComplement
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.property⟩
    · rintro ⟨hV, hD⟩
      exact ⟨⟨y, hD⟩, hV, rfl⟩
  have h : IsConnected (Subtype.val '' s) := he ▸ hW
  exact ⟨Set.image_nonempty.mp h.nonempty, IsInducing.subtypeVal.isPreconnected_image.mp h.isPreconnected⟩

end CodexAIGC.SNCComplementConstantSheaf
