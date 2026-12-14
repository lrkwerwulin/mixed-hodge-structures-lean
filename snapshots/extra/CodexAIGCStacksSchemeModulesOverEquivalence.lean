import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.Topology.Sheaves.Over

/-
The dense-subsite comparison is adapted from Mathlib's Topology/Sheaves/Over.lean
(Joël Riou, Apache-2.0). The module comparison follows Mathlib's
Topology/Sheaves/Module.lean and AlgebraicGeometry/Modules/Sheaf.lean
at 56a005855ea17e0b0958f73ec801ae140b0a1679.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

universe u

namespace CodexAIGC.Stacks.AffineModules

variable {X : Scheme.{u}} (U : X.Opens)

private theorem mem_open_cover {T : Type u} [TopologicalSpace T] {V : Opens T} {s : Sieve V} :
    s ∈ Opens.grothendieckTopology T V ↔ ∀ x ∈ V, ∃ (W : Opens T) (f : W ⟶ V), s f ∧ x ∈ W := .rfl

local instance opensOver_isDenseSubsite :
    U.overEquivalence.functor.IsDenseSubsite
      ((Opens.grothendieckTopology X).over U) (Opens.grothendieckTopology ↥U) where
  functorPushforward_mem_iff {V S} := by
    simp only [mem_open_cover, Sieve.mem_functorPushforward_functor]
    constructor
    · intro H x hxV
      obtain ⟨W, f, hW, hxW⟩ := H ⟨x, V.hom.le hxV⟩ hxV
      exact ⟨_, ((U.overEquivalence.symm.toAdjunction.homEquiv _ _).symm f).left,
        ⟨_, _, 𝟙 _, hW, rfl⟩, _, hxW, rfl⟩
    · intro H x hxV
      obtain ⟨W, f, ⟨W', hW'V, hWW', hSW'V, rfl⟩, hxW⟩ := H x hxV
      exact ⟨_, U.overEquivalence.functor.map hW'V,
        S.downward_closed hSW'V (U.overEquivalence.unitInv.app W'), hWW'.le hxW⟩

local instance opensOverSymmInverse_isDenseSubsite :
    U.overEquivalence.symm.inverse.IsDenseSubsite
      ((Opens.grothendieckTopology X).over U) (Opens.grothendieckTopology ↥U) :=
  inferInstanceAs (U.overEquivalence.functor.IsDenseSubsite ..)

local instance opensOverInverse_isDenseSubsite :
    U.overEquivalence.inverse.IsDenseSubsite
      (Opens.grothendieckTopology ↥U) ((Opens.grothendieckTopology X).over U) :=
  inferInstanceAs (U.overEquivalence.symm.functor.IsDenseSubsite ..)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Sheaves of modules on the site over an open are the actual module sheaves
on the corresponding open subscheme. -/
def overEquivalence :
    SheafOfModules (X.ringCatSheaf.over U) ≌ U.toScheme.Modules := by
  let e := U.overEquivalence.symm
  letI : e.functor.IsContinuous (Opens.grothendieckTopology U.toScheme)
      ((Opens.grothendieckTopology X).over U) :=
    inferInstanceAs (U.overEquivalence.inverse.IsContinuous (Opens.grothendieckTopology ↥U)
      ((Opens.grothendieckTopology X).over U))
  letI : e.inverse.IsContinuous ((Opens.grothendieckTopology X).over U)
      (Opens.grothendieckTopology U.toScheme) :=
    inferInstanceAs (U.overEquivalence.functor.IsContinuous ((Opens.grothendieckTopology X).over U)
      (Opens.grothendieckTopology ↥U))
  let A := X.ringCatSheaf.over U
  let B := U.toScheme.ringCatSheaf
  let φ : B ⟶ (e.functor.sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology U.toScheme) ((Opens.grothendieckTopology X).over U)).obj A := 𝟙 _
  let ψ : A ⟶ (e.inverse.sheafPushforwardContinuous RingCat
      ((Opens.grothendieckTopology X).over U) (Opens.grothendieckTopology U.toScheme)).obj B :=
    ⟨Functor.whiskerRight (NatTrans.op e.counit) A.obj⟩
  refine SheafOfModules.pushforwardPushforwardEquivalence e φ ψ ?_ ?_
  · ext V : 2
    change A.obj.map (e.counit.app V.unop).op =
      A.obj.map (e.counit.app V.unop).op ≫ 𝟙 _
    rw [Category.comp_id]
  · ext V : 2
    change (𝟙 _) ≫ A.obj.map (e.counit.app (e.functor.obj V.unop)).op ≫
      A.obj.map (e.functor.map (e.unit.app V.unop)).op = 𝟙 _
    rw [Category.id_comp, ← A.obj.map_comp, ← op_comp]
    exact (congrArg
      (fun a : e.functor.obj V.unop ⟶ e.functor.obj V.unop => A.obj.map a.op)
      (e.functor_unitIso_comp V.unop)).trans (A.obj.map_id _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The equivalence identifies site restriction with actual open restriction
of a module on a scheme. -/
def overFunctorCompEquivalence :
    SheafOfModules.overFunctor X.ringCatSheaf U ⋙ (overEquivalence U).functor ≅
      restrictFunctor U.ι := by
  let e := U.overEquivalence
  letI : e.inverse.IsContinuous (Opens.grothendieckTopology U.toScheme)
      ((Opens.grothendieckTopology X).over U) :=
    inferInstanceAs (U.overEquivalence.inverse.IsContinuous (Opens.grothendieckTopology ↥U)
      ((Opens.grothendieckTopology X).over U))
  haveI : (e.inverse ⋙ Over.forget U).IsContinuous
      (Opens.grothendieckTopology U.toScheme) (Opens.grothendieckTopology X) :=
    Functor.isContinuous_comp _ _ _ (.over (Opens.grothendieckTopology _) U) _
  let p : U.toScheme.ringCatSheaf ⟶ (e.inverse.sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology U.toScheme) ((Opens.grothendieckTopology X).over U)).obj
        (X.ringCatSheaf.over U) := 𝟙 _
  change SheafOfModules.overFunctor X.ringCatSheaf U ⋙ SheafOfModules.pushforward p ≅
    restrictFunctor U.ι
  refine SheafOfModules.pushforwardComp p (𝟙 (X.ringCatSheaf.over U)) ≪≫
    SheafOfModules.pushforwardCongr ?_
  ext : 2
  funext V
  change 𝟙 _ = (forget₂ CommRingCat RingCat).map ((U.ι.appIso V.unop).inv)
  rw [Scheme.Opens.ι_appIso, Iso.refl_inv]
  exact ((forget₂ CommRingCat RingCat).map_id _).symm

/-- The equivalence sends the unit module on the site over the open
to the structure module of the open subscheme. -/
def overEquivalenceUnit :
    (overEquivalence U).functor.obj (SheafOfModules.unit.{u} _) ≅
      SheafOfModules.unit.{u} U.toScheme.ringCatSheaf :=
  Iso.refl _

end CodexAIGC.Stacks.AffineModules

#print axioms CodexAIGC.Stacks.AffineModules.overEquivalence
#print axioms CodexAIGC.Stacks.AffineModules.overFunctorCompEquivalence
#print axioms CodexAIGC.Stacks.AffineModules.overEquivalenceUnit

