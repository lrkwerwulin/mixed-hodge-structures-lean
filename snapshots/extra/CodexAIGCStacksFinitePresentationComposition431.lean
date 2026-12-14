import CodexAIGCStacksFinitePresentationIdealSheaf
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.RingTheory.FinitePresentation

/-!
SPDX-License-Identifier: Apache-2.0

Unfrozen source-only candidate for both fixed-c496 Stacks02FV statements.
The existing actual FinitePresentation definition from the selected431 source
is reused; no new predicate, finite-presentation hypothesis, quasi-compactness
or quasi-separatedness assumption is added to part(1). Three true Zariski
localizations reduce the composite descent to native RingHom.FinitePresentation
of_comp_finiteType. Part(2) retains its original quasi-separated hypothesis.
The historical Std3 receipts of the old definition source are context only,
not current full-native acceptance of this new source or its import closure.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
universe u

namespace CodexAIGC.Stacks.FinitePresentationComposition431

private theorem ringHomProperty_of_comp_of
    {P P' : MorphismProperty Scheme.{u}}
    {Q Q' : ∀ {R T : Type u} [CommRing R] [CommRing T], (R →+* T) → Prop}
    [HasRingHomProperty P Q] [HasRingHomProperty P' Q']
    (H : ∀ {R T A : Type u} [CommRing R] [CommRing T] [CommRing A],
      ∀ (a : R →+* T) (b : T →+* A), Q (b.comp a) → Q' a → Q b)
    {X Y S : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ S} (h : P (f ≫ g)) (hg : P' g) : P f := by
  wlog hS : IsAffine S generalizing X Y S
  · rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) _
      (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top S))]
    intro U
    have hcomp := IsZariskiLocalAtTarget.restrict h U.1; rw [morphismRestrict_comp] at hcomp
    exact this hcomp (IsZariskiLocalAtTarget.restrict hg U.1) inferInstance
  wlog hY : IsAffine Y generalizing X Y
  · rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) _ (iSup_affineOpens_eq_top Y)]
    intro U
    exact this (by simpa only [morphismRestrict_ι_assoc] using
      HasRingHomProperty.comp_of_isOpenImmersion P (f ⁻¹ᵁ U.1).ι (f ≫ g) h)
      (HasRingHomProperty.comp_of_isOpenImmersion (Q := Q') P' U.1.ι g hg) inferInstance
  wlog hX : IsAffine X generalizing X
  · rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := P) _ (iSup_affineOpens_eq_top X)]
    intro U
    exact this (by simpa only [Category.assoc] using
      HasRingHomProperty.comp_of_isOpenImmersion P U.1.ι (f ≫ g) h) inferInstance
  rw [HasRingHomProperty.iff_of_isAffine (P := P)] at h ⊢
  rw [HasRingHomProperty.iff_of_isAffine (P := P')] at hg
  exact H _ _ h hg

/-- If `X ⟶ S` is locally of finite presentation and `Y ⟶ S` is locally of finite
type, then a factor `X ⟶ Y` is locally of finite presentation. -/
theorem locallyOfFinitePresentation_of_comp {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) [LocallyOfFinitePresentation (f ≫ g)]
    [LocallyOfFiniteType g] : LocallyOfFinitePresentation f :=
  ringHomProperty_of_comp_of
    (P := @LocallyOfFinitePresentation) (P' := @LocallyOfFiniteType)
    (fun a _ h ha ↦ RingHom.FinitePresentation.of_comp_finiteType a h ha)
    (f := f) (g := g) inferInstance inferInstance

/-- If `X ⟶ S` is of finite presentation and `Y ⟶ S` is quasi-separated and locally
of finite type, then a factor `X ⟶ Y` is of finite presentation. -/
theorem finitePresentation_of_comp {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) (hX : AlgebraicGeometry.FinitePresentation (f ≫ g))
    [QuasiSeparated g] [LocallyOfFiniteType g] :
    AlgebraicGeometry.FinitePresentation f := by
  have := hX.1; have := hX.2.1; have := hX.2.2
  exact ⟨locallyOfFinitePresentation_of_comp f g, QuasiCompact.of_comp f g,
    QuasiSeparated.of_comp f g⟩


end CodexAIGC.Stacks.FinitePresentationComposition431

#print axioms CodexAIGC.Stacks.FinitePresentationComposition431.locallyOfFinitePresentation_of_comp
#print axioms CodexAIGC.Stacks.FinitePresentationComposition431.finitePresentation_of_comp
