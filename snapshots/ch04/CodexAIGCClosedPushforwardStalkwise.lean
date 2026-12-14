import CodexAIGCStacksClosedPushforward
import Mathlib.Algebra.Category.ModuleCat.Colimits

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf TopologicalSpace Topology Opposite
open Set
open scoped AlgebraicGeometry

namespace CodexAIGC.ClosedPushforwardStalkwise

variable {R : Type} [Ring R] {A X : TopCat}

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor

set_option maxHeartbeats 350000 in
/-- The empty-preimage argument of Stacks Tag 00AE only needs zero sections
over the empty open, so it applies before sheafification. -/
theorem zero_off_range (i : A ⟶ X) (hi : IsClosedEmbedding i.hom)
    (P : A.Presheaf (ModuleCat R)) (hP : IsZero (P.obj (op ⊥)))
    (x : X) (hx : x ∉ Set.range i.hom) :
    IsZero ((i _* P).stalk x) := by
  let W : Opens X := ⟨(Set.range i.hom)ᶜ, hi.isClosed_range.isOpen_compl⟩
  apply (IsZero.iff_id_eq_zero _).mpr
  apply stalk_hom_ext
  intro V hV
  have hvw : x ∈ V ⊓ W := ⟨hV,hx⟩
  have he : (Opens.map i).obj (V ⊓ W) = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    change i z ∈ V ⊓ W at hz
    exact (hz.2 (Set.mem_range_self z)).elim
  have h0 : IsZero ((i _* P).obj (op (V ⊓ W))) := by
    change IsZero (P.obj (op ((Opens.map i).obj (V ⊓ W))))
    rw [he]
    exact hP
  have hg : (i _* P).germ (V ⊓ W) x hvw = 0 := h0.eq_of_src _ _
  have hr := (i _* P).germ_res (homOfLE (inf_le_left : V ⊓ W ≤ V)) x hvw
  rw [Category.comp_id, comp_zero, ← hr, hg, comp_zero]

theorem stalkPushforward_natural (i : A ⟶ X) {P Q : A.Presheaf (ModuleCat R)}
    (m : P ⟶ Q) (a : A) :
    P.stalkPushforward (ModuleCat R) i a ≫ (stalkFunctor (ModuleCat R) a).map m =
      (stalkFunctor (ModuleCat R) (i a)).map ((TopCat.Presheaf.pushforward (ModuleCat R) i).map m) ≫
        Q.stalkPushforward (ModuleCat R) i a := by
  apply stalk_hom_ext
  intro U hU
  simp only [stalkPushforward_germ_assoc, stalkFunctor_map_germ, stalkFunctor_map_germ_assoc,
    stalkPushforward_germ]
  rfl

/-- Pushforward by a closed embedding preserves stalkwise isomorphisms
between presheaves with zero sections on the empty open. -/
theorem stalkwise_iso (i : A ⟶ X) (hi : IsClosedEmbedding i.hom)
    {P Q : A.Presheaf (ModuleCat R)} (m : P ⟶ Q)
    (hP : IsZero (P.obj (op ⊥))) (hQ : IsZero (Q.obj (op ⊥)))
    (hm : ∀ a : A, IsIso ((stalkFunctor (ModuleCat R) a).map m)) (x : X) :
    IsIso ((stalkFunctor (ModuleCat R) x).map ((TopCat.Presheaf.pushforward (ModuleCat R) i).map m)) := by
  by_cases hx : x ∈ Set.range i.hom
  · obtain ⟨a,rfl⟩ := hx
    letI := hm a
    letI := stalkPushforward.stalkPushforward_iso_of_isInducing (ModuleCat R) (f := i) hi.isInducing P a
    letI := stalkPushforward.stalkPushforward_iso_of_isInducing (ModuleCat R) (f := i) hi.isInducing Q a
    let u := (stalkFunctor (ModuleCat R) (i a)).map ((TopCat.Presheaf.pushforward (ModuleCat R) i).map m)
    haveI : IsIso (u ≫ Q.stalkPushforward (ModuleCat R) i a) := by
      change IsIso (((stalkFunctor (ModuleCat R) (i a)).map
        ((TopCat.Presheaf.pushforward (ModuleCat R) i).map m)) ≫ Q.stalkPushforward (ModuleCat R) i a)
      rw [← stalkPushforward_natural i m a]
      infer_instance
    exact IsIso.of_isIso_comp_right u (Q.stalkPushforward (ModuleCat R) i a)
  · exact (zero_off_range i hi P hP x hx).isIso
      (zero_off_range i hi Q hQ x hx) _

end CodexAIGC.ClosedPushforwardStalkwise

#print axioms CodexAIGC.ClosedPushforwardStalkwise.stalkwise_iso

