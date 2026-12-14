import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Stalks

/-
SPDX-License-Identifier: Apache-2.0
Reused from AxiomMath/Stacks commit c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: StacksFrontier/Topology/Sheaves/ClosedImmersion/Pushforward.lean
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/Topology/Sheaves/ClosedImmersion/Pushforward.lean
Selected generic stalk lemmas, under the user's explicit trust instruction.
Only namespace, module syntax, and registration attributes are adapted for Lean 4.31.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology TopCat
open scoped AlgebraicGeometry
universe v u
namespace CodexAIGC.Stacks.ClosedImmersionSheaves
open TopCat.Presheaf
attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor

variable {C : Type u} [Category.{v} C] {X Z : TopCat.{v}}

/-! ### Stalks of `i_* F` at points outside the image -/

section Stalks

variable [HasColimits.{v} C] (i : Z ⟶ X) {F : Z.Presheaf C} (hF : F.IsSheaf)

omit [HasColimits.{v} C] in
/-- If `V ⊆ X` is open with `i⁻¹(V) = ∅`, then the sections `(i_* F)(V) = F(∅)` of the
pushforward over `V` form a terminal object: a sheaf has terminal sections over `∅`. -/
noncomputable def isTerminalPushforwardObj (V : Opens X) (hV : (Opens.map i).obj V = ⊥) :
    IsTerminal ((i _* F).obj (op V)) :=
  TopCat.Sheaf.isTerminalOfEqEmpty (⟨F, hF⟩ : Z.Sheaf C) hV

/-- If `x` lies in an open `W` with `i⁻¹(W) = ∅`, then the germ map
`(i_* F)(W) ⟶ (i_* F)_x` is an isomorphism.

The inverse is the map out of the stalk colimit induced by the cocone whose leg at a
neighbourhood `V` of `x` is the unique morphism `(i_* F)(V) ⟶ (i_* F)(W)` into the terminal
object `(i_* F)(W)`; its naturality is automatic. That this inverse is a section of the germ
map is checked neighbourhood by neighbourhood after restricting to `V ⊓ W`, whose sections
are terminal too, so the two competing morphisms `(i_* F)(V) ⟶ (i_* F)(V ⊓ W)` coincide. -/
noncomputable def pushforwardStalkIsoOfEmptyPreimage
    (x : X) (W : Opens X) (hxW : x ∈ W) (hW : (Opens.map i).obj W = ⊥) :
    (i _* F).obj (op W) ≅ stalk (i _* F) x := by
  have hT : ∀ V : Opens X, V ≤ W → IsTerminal ((i _* F).obj (op V)) := by
    intro V hVW
    refine isTerminalPushforwardObj i hF V (le_antisymm ?_ bot_le)
    intro z hz
    have h2 : z ∈ (Opens.map i).obj W := hVW hz
    rw [hW] at h2
    exact h2
  have hTW : IsTerminal ((i _* F).obj (op W)) := hT W le_rfl
  let c : Cocone ((OpenNhds.inclusion x).op ⋙ (i _* F)) :=
    { pt := (i _* F).obj (op W)
      ι := { app := fun _ => hTW.from _
             naturality := fun _ _ _ => hTW.hom_ext _ _ } }
  refine ⟨germ (i _* F) W x hxW, colimit.desc _ c, hTW.hom_ext _ _, ?_⟩
  refine stalk_hom_ext _ fun V hxV => ?_
  have hxV' : x ∈ V ⊓ W := ⟨hxV, hxW⟩
  have hTV' : IsTerminal ((i _* F).obj (op (V ⊓ W))) := hT (V ⊓ W) inf_le_right
  have e1 : (i _* F).map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op ≫
      germ (i _* F) (V ⊓ W) x hxV' = germ (i _* F) V x hxV :=
    germ_res (i _* F) (homOfLE inf_le_left) x hxV'
  have e2 : (i _* F).map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op ≫
      germ (i _* F) (V ⊓ W) x hxV' = germ (i _* F) W x hxW :=
    germ_res (i _* F) (homOfLE inf_le_right) x hxV'
  have key : hTW.from ((i _* F).obj (op V)) ≫
      (i _* F).map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op
      = (i _* F).map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op := hTV'.hom_ext _ _
  have hdesc : germ (i _* F) V x hxV ≫ colimit.desc _ c
      = hTW.from ((i _* F).obj (op V)) := colimit.ι_desc c (op ⟨V, hxV⟩)
  rw [Category.comp_id, ← Category.assoc, hdesc, ← e2, ← Category.assoc, key, e1]

/-- **Stacks 00AE, the stalks of `i_* F` away from `Z`.** For `i : Z ⟶ X` a closed embedding,
`F` a sheaf on `Z` and `x ∈ X` not in the image of `i`, the stalk `(i_* F)_x` is a terminal
object of the target category: a singleton for sheaves of sets, `0` for abelian sheaves, a
final object for sheaves of algebraic structures.

The complement of the (closed) image is an open neighbourhood `W` of `x` with `i⁻¹(W) = ∅`,
so `pushforwardStalkIsoOfEmptyPreimage` identifies the stalk with the terminal object
`(i_* F)(W) = F(∅)`. -/
noncomputable def isTerminalStalkPushforwardOfNotMemRange
    (hi : IsClosedEmbedding (ConcreteCategory.hom i)) (x : X)
    (hx : x ∉ Set.range (ConcreteCategory.hom i)) :
    IsTerminal (stalk (i _* F) x) := by
  let W : Opens X := ⟨(Set.range (ConcreteCategory.hom i))ᶜ, hi.isClosed_range.isOpen_compl⟩
  have hW : (Opens.map i).obj W = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro z hz
    exact absurd (Set.mem_range_self z) hz
  exact IsTerminal.ofIso (isTerminalPushforwardObj i hF W hW)
    (pushforwardStalkIsoOfEmptyPreimage i hF x W hx hW)

end Stalks

end CodexAIGC.Stacks.ClosedImmersionSheaves
