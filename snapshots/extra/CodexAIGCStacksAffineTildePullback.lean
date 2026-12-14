import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Adjunction.Unique

/-
SPDX-License-Identifier: Apache-2.0
Adapted from AxiomMath/Stacks c496df0d9beea9deaeabcea8492605f9a0a2313b.
StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/AffineTilde.lean
SHA-256 d29a27a32408dd103569bd5bd476c0ade5b640f62188aa84e59ae3b114e35aea
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open scoped ChangeOfRings

universe u

namespace CodexAIGC.Stacks

/-- The global sections of a pushforward along `Spec φ` are the global sections of the module
itself, with the scalars restricted along `φ`; the underlying map is the identity. -/
noncomputable def pushforwardΓLinearEquiv
    (R S : CommRingCat.{u}) (φ : R ⟶ S) (N : (Spec S).Modules) :
    ((moduleSpecΓFunctor (R := R)).obj
        ((Scheme.Modules.pushforward (Spec.map φ)).obj N)) ≃ₗ[R]
      ((ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := S)).obj N)) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change @SMul.smul Γ(Spec S, ⊤) Γ(N, ⊤) _
      ((Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv r)) x =
      @SMul.smul Γ(Spec S, ⊤) Γ(N, ⊤) _ ((Scheme.ΓSpecIso S).inv (φ r)) x
    congr 1
    exact congr($(Scheme.ΓSpecIso_inv_naturality φ) r).symm

/-- Pushforward along a morphism of affine schemes restricts the scalar action on global
sections; the underlying map of this comparison is the identity. -/
noncomputable def pushforwardΓIso (R S : CommRingCat.{u}) (φ : R ⟶ S) :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  NatIso.ofComponents (fun N ↦ LinearEquiv.toModuleIso (pushforwardΓLinearEquiv R S φ N))
    (fun h ↦ by ext x; rfl)

/-- Pullback along the map of affine schemes induced by `f : R ⟶ S` carries the associated sheaf
of an `R`-module to the associated sheaf of its extension of scalars to `S`, naturally in the
module. -/
noncomputable def pullbackTildeIso (R S : CommRingCat.{u}) (f : R ⟶ S) :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map f) ≅
      ModuleCat.extendScalars f.hom ⋙ tilde.functor S :=
  ((tilde.adjunction.comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))).ofNatIsoRight
      (pushforwardΓIso R S f)).leftAdjointUniq
    ((ModuleCat.extendRestrictScalarsAdj f.hom).comp tilde.adjunction)

/-- The canonical affine pullback comparison sends the pullback of the global
section represented by `m` to the global section represented by `1 ⊗ m`.
Here the first map is the pullback--pushforward adjunction unit. -/
theorem pullbackTildeIso_hom_app_unit_toOpen
    (R S : CommRingCat.{u}) (f : R ⟶ S) (M : ModuleCat R) (m : M) :
    ((pullbackTildeIso R S f).hom.app M).val.app (.op ⊤)
      (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).unit.app
        (tilde M)).val.app (.op ⊤) (tilde.toOpen M ⊤ m)) =
    tilde.toOpen ((ModuleCat.extendScalars f.hom).obj M) ⊤
      ((1 : S) ⊗ₜ[R, f.hom] m) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    ((tilde.adjunction.comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))).ofNatIsoRight
        (pushforwardΓIso R S f))
    ((ModuleCat.extendRestrictScalarsAdj f.hom).comp tilde.adjunction) M
  simp only [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Adjunction.comp_unit_app] at h
  exact congr($(h).hom m)


end CodexAIGC.Stacks

#print axioms CodexAIGC.Stacks.pushforwardΓLinearEquiv
#print axioms CodexAIGC.Stacks.pushforwardΓIso
#print axioms CodexAIGC.Stacks.pullbackTildeIso
#print axioms CodexAIGC.Stacks.pullbackTildeIso_hom_app_unit_toOpen
