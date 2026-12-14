import CodexAIGCStacksAffineBaseChangeMap431
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the exact c496df0d9beea9deaeabcea8492605f9a0a2313b
AxiomMath/Stacks AffineBaseChangeIso/Affine.lean and
AffineBaseChangeLocality/GlobalSectionsAffineCase.lean.
These are actual canonical-mate component, unit, and isomorphism-transport
primitives over the original native431 Scheme.Modules. They do not assert
the general cartesian affine 02KG comparison or any flattening theorem.
All new targets remain native pending.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.TwoSquare
open AlgebraicGeometry

universe u

namespace CodexAIGC.Stacks.AffineBaseChange431

/-- The inverse image of sheaves of modules along an isomorphism of schemes is faithful. -/
instance pullback_faithful_of_isIso {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e] :
    (Scheme.Modules.pullback e).Faithful :=
  Functor.Faithful.of_comp_iso (G := Scheme.Modules.pullback (inv e))
    (Scheme.Modules.pullbackComp (inv e) e ≪≫
      Scheme.Modules.pullbackCongr (IsIso.inv_hom_id e) ≪≫ Scheme.Modules.pullbackId Y)

/-- The inverse image of sheaves of modules along an isomorphism of schemes is full. -/
instance pullback_full_of_isIso {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e] :
    (Scheme.Modules.pullback e).Full :=
  Functor.Full.of_comp_faithful_iso (G := Scheme.Modules.pullback (inv e))
    (Scheme.Modules.pullbackComp (inv e) e ≪≫
      Scheme.Modules.pullbackCongr (IsIso.inv_hom_id e) ≪≫ Scheme.Modules.pullbackId Y)

/-- The direct image of sheaves of modules along an isomorphism of schemes is faithful. -/
instance pushforward_faithful_of_isIso {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e] :
    (Scheme.Modules.pushforward e).Faithful :=
  Functor.Faithful.of_comp_iso (G := Scheme.Modules.pushforward (inv e))
    (Scheme.Modules.pushforwardComp e (inv e) ≪≫
      Scheme.Modules.pushforwardCongr (IsIso.hom_inv_id e) ≪≫ Scheme.Modules.pushforwardId X)

/-- The direct image of sheaves of modules along an isomorphism of schemes is full. -/
instance pushforward_full_of_isIso {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e] :
    (Scheme.Modules.pushforward e).Full :=
  Functor.Full.of_comp_faithful_iso (G := Scheme.Modules.pushforward (inv e))
    (Scheme.Modules.pushforwardComp e (inv e) ≪≫
      Scheme.Modules.pushforwardCongr (IsIso.hom_inv_id e) ≪≫ Scheme.Modules.pushforwardId X)

/-- The three factors of a mate: the image under the lower left adjoint of the image under the
left-hand functor of the unit of the upper adjunction, the image under the lower left adjoint
of the given 2-cell, and the counit of the lower adjunction. -/
theorem mateEquiv_symm_natTrans_app {C D E F : Type*} [Category C] [Category D] [Category E]
    [Category F] {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare R₁ H G R₂) (c : C) :
    ((mateEquiv adj₁ adj₂).symm α).app c =
      L₂.map (G.map (adj₁.unit.app c)) ≫ L₂.map (α.app (L₁.obj c)) ≫
        adj₂.counit.app (H.obj (L₁.obj c)) := by
  simp [mateEquiv]

section IsoSquare

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- The three factors of the canonical base-change morphism of a commutative square: the image
under `g^*` of the direct image along `f` of the unit of the pullback--pushforward adjunction
along `g'`, the image under `g^*` of the identification of the two composite direct images
around the square, and the counit of the pullback--pushforward adjunction along `g`. -/
theorem baseChangeNatTrans_app_eq (w : g' ≫ f = f' ≫ g) (M : X.Modules) :
    (baseChangeNatTrans w).app M =
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app M)) ≫
        (Scheme.Modules.pullback g).map
          ((pushforwardSquareIso w).hom.app
            ((Scheme.Modules.pullback g').obj M)) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction g).counit.app
          ((Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback g').obj M)) := by
  rw [baseChangeNatTrans_eq w]
  exact mateEquiv_symm_natTrans_app (Scheme.Modules.pullbackPushforwardAdjunction g')
    (Scheme.Modules.pullbackPushforwardAdjunction g)
    (TwoSquare.mk _ _ _ _ (pushforwardSquareIso w).hom) M

/-- **Base change along a square of isomorphisms.**  If the two horizontal morphisms of a
commutative square of schemes are isomorphisms, its canonical base-change morphism is
invertible at every sheaf of modules.  No quasi-coherence is needed: the inverse image along
an isomorphism is fully faithful, so the unit of its adjunction is invertible, and likewise
the direct image is fully faithful, so the counit is invertible; the middle factor of
`baseChangeNatTrans_app_eq` is the image of an isomorphism. -/
theorem isIso_baseChangeNatTrans_of_isIso_horiz (w : g' ≫ f = f' ≫ g) [IsIso g] [IsIso g']
    (M : X.Modules) : IsIso ((baseChangeNatTrans w).app M) := by
  have hu : IsIso (Scheme.Modules.pullbackPushforwardAdjunction g').unit :=
    Adjunction.unit_isIso_of_L_fully_faithful _
  have hc : IsIso (Scheme.Modules.pullbackPushforwardAdjunction g).counit :=
    Adjunction.counit_isIso_of_R_fully_faithful _
  have hu' : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app M) :=
    NatIso.isIso_app_of_isIso _ M
  have a1 : IsIso ((Scheme.Modules.pullback g).map ((Scheme.Modules.pushforward f).map
      ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app M))) :=
    Functor.map_isIso _ _
  have a2 : IsIso ((Scheme.Modules.pullback g).map
      ((pushforwardSquareIso w).hom.app
        ((Scheme.Modules.pullback g').obj M))) :=
    Functor.map_isIso _ _
  have a3 : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction g).counit.app
      ((Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback g').obj M))) :=
    NatIso.isIso_app_of_isIso _ _
  rw [baseChangeNatTrans_app_eq w M]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ a1 (@IsIso.comp_isIso _ _ _ _ _ _ _ a2 a3)

end IsoSquare

section Top

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- On global sections the base-change morphism carries the unit of the adjunction for the
lower horizontal morphism to the unit of the adjunction for the upper one. -/
lemma baseChangeNatTrans_app_app_top (w : g' ≫ f = f' ≫ g) (F : X.Modules) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        ((Scheme.Modules.pushforward f).obj F)).app ⊤ ≫
      ((baseChangeNatTrans w).app F).app (g ⁻¹ᵁ ⊤) =
    ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app F).app (f ⁻¹ᵁ ⊤) := by
  have h := unit_mateEquiv_symm (Scheme.Modules.pullbackPushforwardAdjunction g')
    (Scheme.Modules.pullbackPushforwardAdjunction g)
    (TwoSquare.mk _ _ _ _ (pushforwardSquareIso w).hom) F
  have h2 := congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤) h
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    pushforwardSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app, Functor.id_obj] at h2
  refine h2.symm.trans ?_
  refine Eq.trans ?_ (Category.comp_id _)
  congr 1
  refine Eq.trans ?_ (((Scheme.Modules.pullback g').obj F).presheaf.map_id _)
  exact congrArg ((Scheme.Modules.pullback g').obj F).presheaf.map (Subsingleton.elim _ _)

end Top

section Spectra

variable {A B A' B' : CommRingCat.{u}} {pb : A ⟶ B} {qa : A ⟶ A'} {qb : B ⟶ B'} {pb' : A' ⟶ B'}

/-- The commutative square of spectra attached to a commutative square of rings. -/
lemma specSquareOfRingSquare (hw : pb ≫ qb = qa ≫ pb') :
    Spec.map qb ≫ Spec.map pb = Spec.map pb' ≫ Spec.map qa := by
  rw [← Spec.map_comp, ← Spec.map_comp, hw]


end Spectra

end CodexAIGC.Stacks.AffineBaseChange431

#print axioms CodexAIGC.Stacks.AffineBaseChange431.pullback_faithful_of_isIso
#print axioms CodexAIGC.Stacks.AffineBaseChange431.pullback_full_of_isIso
#print axioms CodexAIGC.Stacks.AffineBaseChange431.pushforward_faithful_of_isIso
#print axioms CodexAIGC.Stacks.AffineBaseChange431.pushforward_full_of_isIso
#print axioms CodexAIGC.Stacks.AffineBaseChange431.mateEquiv_symm_natTrans_app
#print axioms CodexAIGC.Stacks.AffineBaseChange431.baseChangeNatTrans_app_eq
#print axioms CodexAIGC.Stacks.AffineBaseChange431.isIso_baseChangeNatTrans_of_isIso_horiz
#print axioms CodexAIGC.Stacks.AffineBaseChange431.baseChangeNatTrans_app_app_top
#print axioms CodexAIGC.Stacks.AffineBaseChange431.specSquareOfRingSquare
