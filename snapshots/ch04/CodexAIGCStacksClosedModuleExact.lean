import CodexAIGCStacksClosedPushforward
import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-
SPDX-License-Identifier: Apache-2.0
Adapted proof from AxiomMath/Stacks commit c496df0d9beea9deaeabcea8492605f9a0a2313b:
StacksFrontier/Topology/Sheaves/ClosedImmersion/AbelianPushforwardExact.lean
StacksFrontier/Topology/Sheaves/ClosedImmersion/AbelianExact.lean
The upstream stalk argument is used for ModuleCat R, with the native exactness detector.
Lean 4.31 uses zero-based exact_tfae positions 1 and 3 for the same two propositions.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
universe u
namespace CodexAIGC.Stacks.ClosedModuleExact
open TopCat.Presheaf
attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor
variable (R : Type u) [Ring R] {Z X : TopCat.{u}} (i : Z ⟶ X)

theorem stalk_naturality {F G : TopCat.Presheaf (ModuleCat.{u} R) Z} (φ : F ⟶ G) (z : Z) :
    F.stalkPushforward (ModuleCat.{u} R) i z ≫ (stalkFunctor (ModuleCat.{u} R) z).map φ =
      (stalkFunctor (ModuleCat.{u} R) (i.hom z)).map
        ((TopCat.Presheaf.pushforward (ModuleCat.{u} R) i).map φ) ≫
          G.stalkPushforward (ModuleCat.{u} R) i z := by
  let P := stalkFunctor (ModuleCat.{u} R) z
  let Q := stalkFunctor (ModuleCat.{u} R) (i.hom z)
  dsimp [P,Q,TopCat.Presheaf.stalkFunctor]
  change F.stalkPushforward (ModuleCat.{u} R) i z ≫ P.map φ =
    Q.map ((TopCat.Presheaf.pushforward (ModuleCat.{u} R) i).map φ) ≫
      G.stalkPushforward (ModuleCat.{u} R) i z
  dsimp [P,Q]
  apply TopCat.Presheaf.stalk_hom_ext _
  intro U hU
  rw [← Category.assoc,TopCat.Presheaf.stalkPushforward_germ,
    TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map i).obj U) z hU φ]
  simp

def stalkIso (hi : IsInducing i.hom) (z : Z) :
    TopCat.Sheaf.pushforward (ModuleCat.{u} R) i ⋙
        TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙ stalkFunctor (ModuleCat.{u} R) (i.hom z) ≅
      TopCat.Sheaf.forget (ModuleCat.{u} R) Z ⋙ stalkFunctor (ModuleCat.{u} R) z :=
  NatIso.ofComponents
    (fun A => @asIso _ _ _ _ (stalkPushforward (ModuleCat.{u} R) i A.1 z)
      (stalkPushforward.stalkPushforward_iso_of_isInducing (C := ModuleCat.{u} R) hi A.1 z))
    (fun {_ _} φ => (stalk_naturality R i φ.hom z).symm)

theorem zero_stalk (hi : IsClosedEmbedding i.hom) (A : TopCat.Sheaf (ModuleCat.{u} R) Z)
    (x : X) (hx : x ∉ Set.range i.hom) :
    IsZero ((TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙ stalkFunctor (ModuleCat.{u} R) x).obj
      ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) i).obj A)) := by
  have h := ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange i A.2 hi x hx
  exact (isZero_zero (ModuleCat.{u} R)).of_iso (HasZeroObject.zeroIsoIsTerminal h).symm

instance additive : (TopCat.Sheaf.pushforward (ModuleCat.{u} R) i).Additive where
  map_add := by intros; rfl

theorem preservesFinite (hi : IsClosedEmbedding i.hom) :
    PreservesFiniteLimits (TopCat.Sheaf.pushforward (ModuleCat.{u} R) i) ∧
      PreservesFiniteColimits (TopCat.Sheaf.pushforward (ModuleCat.{u} R) i) := by
  refine ((Functor.exact_tfae (TopCat.Sheaf.pushforward (ModuleCat.{u} R) i)).out 1 3).mp ?_
  intro S hS
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  by_cases hx : x ∈ Set.range i.hom
  · obtain ⟨z,rfl⟩ := hx
    exact ShortComplex.exact_of_iso
      (ShortComplex.mapNatIso S (stalkIso R i hi.isInducing z)).symm
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS z)
  · exact ShortComplex.exact_of_isZero_X₂ _ (zero_stalk R i hi S.X₂ x hx)

end CodexAIGC.Stacks.ClosedModuleExact
