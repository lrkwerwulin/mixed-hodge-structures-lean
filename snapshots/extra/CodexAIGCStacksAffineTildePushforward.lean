import CodexAIGCStacksAffineTildePullback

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

universe u

namespace CodexAIGC.Stacks

/-- The global sections of the pushforward of an associated sheaf: for an `S`-module `N`, the
`R`-module of global sections of `Spec φ_* Ñ` is `N` with its scalars restricted along `φ`,
naturally in `N`. -/
noncomputable def pushforwardTildeΓIso (R S : CommRingCat.{u}) (φ : R ⟶ S) :
    ModuleCat.restrictScalars φ.hom ≅
      tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor (R := R) :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (tilde.toTildeΓNatIso (R := S)) (ModuleCat.restrictScalars φ.hom) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (tilde.functor S) (pushforwardΓIso R S φ).symm

/-- The canonical comparison from the sheaf associated to the restriction of scalars of an
`S`-module to the pushforward along `Spec φ` of the sheaf associated to that module: apply
`tilde` to `pushforwardTildeΓIso` and then the counit `Scheme.Modules.fromTildeΓNatTrans` of
the tilde--global-sections adjunction over `R`. -/
noncomputable def pushforwardTildeNatTrans (R S : CommRingCat.{u}) (φ : R ⟶ S) :
    ModuleCat.restrictScalars φ.hom ⋙ tilde.functor R ⟶
      tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ) :=
  Functor.whiskerRight (pushforwardTildeΓIso R S φ).hom (tilde.functor R) ≫
    Functor.whiskerLeft (tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ))
      (Scheme.Modules.fromTildeΓNatTrans (R := R))

/-- Every component of `pushforwardTildeNatTrans` is an isomorphism. -/
instance isIso_pushforwardTildeNatTrans_app (R S : CommRingCat.{u}) (φ : R ⟶ S)
    (N : ModuleCat S) : IsIso ((pushforwardTildeNatTrans R S φ).app N) := by
  haveI : IsIso (tilde N).fromTildeΓ :=
    isIso_fromTildeΓ_iff.mpr ⟨N, ⟨Iso.refl _⟩⟩
  haveI : IsIso ((Scheme.Modules.pushforward (Spec.map φ)).obj (tilde N)).fromTildeΓ :=
    isIso_fromTildeΓ_pushforward φ (tilde N)
  change IsIso ((tilde.functor R).map ((pushforwardTildeΓIso R S φ).hom.app N) ≫
    ((Scheme.Modules.pushforward (Spec.map φ)).obj (tilde N)).fromTildeΓ)
  infer_instance

/-- `pushforwardTildeNatTrans` is an isomorphism of functors. -/
instance isIso_pushforwardTildeNatTrans (R S : CommRingCat.{u}) (φ : R ⟶ S) :
    IsIso (pushforwardTildeNatTrans R S φ) := NatIso.isIso_of_isIso_app _

/-- Pushforward along the map of affine schemes induced by `φ : R ⟶ S` carries the associated
sheaf of an `S`-module to the associated sheaf of its restriction of scalars along `φ`, naturally
in the module. -/
noncomputable def pushforwardTildeIso (R S : CommRingCat.{u}) (φ : R ⟶ S) :
    tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ) ≅
      ModuleCat.restrictScalars φ.hom ⋙ tilde.functor R :=
  (asIso (pushforwardTildeNatTrans R S φ)).symm

/-- The comparison `pushforwardTildeNatTrans` is normalized by the canonical maps from the
underlying modules: on global sections it sends the section of the associated sheaf of the
restricted `R`-module represented by `n` to the section of the associated sheaf of `N`
represented by the same `n`. -/
theorem pushforwardTildeNatTrans_app_toOpen
    (R S : CommRingCat.{u}) (φ : R ⟶ S) (N : ModuleCat S) (n : N) :
    ((pushforwardTildeNatTrans R S φ).app N).val.app (Opposite.op (⊤ : (Spec R).Opens))
      (tilde.toOpen ((ModuleCat.restrictScalars φ.hom).obj N) (⊤ : (Spec R).Opens) n) =
    tilde.toOpen N (⊤ : (Spec S).Opens) n := by
  set M := (Scheme.Modules.pushforward (Spec.map φ)).obj (tilde N)
  set η := (pushforwardTildeΓIso R S φ).hom.app N
  change ((modulesSpecToSheaf.map (tilde.map η)).1.app (.op ⊤) ≫
      (modulesSpecToSheaf.map M.fromTildeΓ).1.app (.op ⊤))
    (tilde.toOpen ((ModuleCat.restrictScalars φ.hom).obj N) ⊤ n) = _
  have h₁ : (modulesSpecToSheaf.map (tilde.map η)).1.app (.op ⊤)
      (tilde.toOpen ((ModuleCat.restrictScalars φ.hom).obj N) ⊤ n) =
      tilde.toOpen ((moduleSpecΓFunctor (R := R)).obj M) ⊤ (η n) := by
    exact (congrArg (fun g ↦ g.hom n) (tilde.toOpen_map_app η (⊤ : (Spec R).Opens)) :)
  have h₂ : (modulesSpecToSheaf.map M.fromTildeΓ).1.app (.op ⊤)
      (tilde.toOpen ((moduleSpecΓFunctor (R := R)).obj M) ⊤ (η n)) = η n := by
    have hh := congr($(Scheme.Modules.toOpen_fromTildeΓ_app M (⊤ : (Spec R).Opens)) (η n))
    refine Eq.trans (CategoryTheory.comp_apply _ _ _).symm (hh.trans ?_)
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id,
      LinearMap.id_coe]
    rfl
  exact (CategoryTheory.comp_apply _ _ _).trans
    ((congrArg ((modulesSpecToSheaf.map M.fromTildeΓ).1.app (.op ⊤)) h₁).trans h₂)

/-- The canonical affine pushforward comparison is normalized by the canonical identifications of
a module with the global sections of its associated sheaf: its component at `N` sends the global
section represented by `n` on `Spec S` to the global section represented by the same element of
the restricted `R`-module on `Spec R`. -/
theorem pushforwardTildeIso_hom_app_toOpen
    (R S : CommRingCat.{u}) (φ : R ⟶ S) (N : ModuleCat S) (n : N) :
    ((pushforwardTildeIso R S φ).hom.app N).val.app (Opposite.op (⊤ : (Spec R).Opens))
      (tilde.toOpen N (⊤ : (Spec S).Opens) n) =
    tilde.toOpen ((ModuleCat.restrictScalars φ.hom).obj N) (⊤ : (Spec R).Opens) n := by
  have hid := congrArg (fun g ↦ g.val.app (Opposite.op (⊤ : (Spec R).Opens)))
    ((pushforwardTildeIso R S φ).inv_hom_id_app N)
  change ((pushforwardTildeIso R S φ).inv.app N).val.app (.op ⊤) ≫
      ((pushforwardTildeIso R S φ).hom.app N).val.app (.op ⊤) = 𝟙 _ at hid
  rw [← pushforwardTildeNatTrans_app_toOpen R S φ N n]
  change (((pushforwardTildeIso R S φ).inv.app N).val.app (.op ⊤) ≫
      ((pushforwardTildeIso R S φ).hom.app N).val.app (.op ⊤))
    (tilde.toOpen ((ModuleCat.restrictScalars φ.hom).obj N) ⊤ n) = _
  rw [hid]
  rfl

end CodexAIGC.Stacks

#print axioms CodexAIGC.Stacks.pushforwardTildeΓIso
#print axioms CodexAIGC.Stacks.pushforwardTildeNatTrans
#print axioms CodexAIGC.Stacks.pushforwardTildeIso
#print axioms CodexAIGC.Stacks.pushforwardTildeNatTrans_app_toOpen
#print axioms CodexAIGC.Stacks.pushforwardTildeIso_hom_app_toOpen
