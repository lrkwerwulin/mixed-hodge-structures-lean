import CodexAIGCStacksFiniteOverSmoothAffineFactorization431
import CodexAIGCStacksSchemeFiniteNeighborhood431
import CodexAIGCStacksFinitePresentationComposition431
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
SPDX-License-Identifier: Apache-2.0

Unfrozen source-only complete fixed-c496 Stacks052E assembler. The original
f/x/asFiber local dimension and original EtaleNeighborhood carrier are kept,
with all smoothness, elementarity, finite/singleton, original square, actual
purely transcendental residue-field map and conditional finite-presentation
fields. No finite-neighborhood existence or other desired conclusion is a
new premise. The selected genuine producers discharge every intermediate input.

This file is a draft. The generic scheme finite-neighborhood producer and the
02FV finite-presentation descent are separate source candidates, and their
freezing, independent reviews and new Lean/kernel acceptance remain pending.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CodexAIGC.Stacks.FiniteOverSmoothAffineFactorization431
universe u

namespace CodexAIGC.Stacks.FiniteOverSmoothMain431

/-- The actual native smooth-dimension composition law, with an etale first
map of dimension zero, preserves the specified relative dimension n. -/
private theorem smoothOfRelativeDimension_etale_comp {X Y Z : Scheme.{u}} (n : ℕ)
    (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f] [SmoothOfRelativeDimension n g] :
    SmoothOfRelativeDimension n (f ≫ g) := by
  have h : SmoothOfRelativeDimension (0 + n) (f ≫ g) := inferInstance
  rwa [zero_add] at h

theorem exists_finite_over_smooth_of_locallyOfFiniteType
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (x : X) (n : ℕ)
    (hdim : AffineModules.topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = n) :
    ∃ (Y : Scheme.{u}) (h : Y ⟶ S) (N : EtaleNeighborhood X x) (π : N.scheme ⟶ Y),
      SmoothOfRelativeDimension n h ∧ N.IsElementary ∧ IsFinite π ∧
      {z : N.scheme | π z = π N.point} = {N.point} ∧
      N.toBase ≫ f = π ≫ h ∧
      (∃ hy : h (π N.point) = f x,
        letI : Algebra (S.residueField (f x)) (Y.residueField (π N.point)) :=
          (((S.residueFieldCongr hy).inv ≫ h.residueFieldMap (π N.point)).hom).toAlgebra
        PurelyTranscendental (S.residueField (f x)) (Y.residueField (π N.point))) ∧
      (LocallyOfFinitePresentation f → FinitePresentation π) := by
  obtain ⟨X₀, Y₀, ι, π₀, hY, x₀, hιopen, hιx, hsmooth, hπft, hisol, hsq, hy₀, hpt₀⟩ :=
    FiniteOverSmoothAffineFactorization431.exists_quasiFinite_over_affineSpace f x n hdim
  have _ : IsOpenImmersion ι := hιopen
  have _ : SmoothOfRelativeDimension n hY := hsmooth
  have _ : LocallyOfFiniteType π₀ := hπft
  obtain ⟨⟨W, hWelem, V, hspec⟩⟩ :=
    SchemeFiniteNeighborhood431.exists_etaleNeighborhood_finiteAt π₀ x₀ hisol
  obtain ⟨hVfin, ⟨v, hv, hvuniq⟩, hvrest⟩ := hspec
  obtain ⟨hvx, hvres⟩ := hvrest v hv
  set π := V.ι ≫ pullback.snd π₀ W.toBase with hπ
  set gX := (V.ι ≫ pullback.fst π₀ W.toBase) ≫ ι with hgX
  set hm : W.scheme ⟶ S := W.toBase ≫ hY with hhm
  have hgXv : gX v = x := by
    change ι ((V.ι ≫ pullback.fst π₀ W.toBase) v) = x
    exact (congrArg (fun z : ↥X₀ => ι z) hvx).trans hιx
  have _ : Etale (V.ι ≫ pullback.fst π₀ W.toBase) := by infer_instance
  have hgXetale : Etale gX := by
    rw [hgX]
    infer_instance
  set N : EtaleNeighborhood X x :=
    { scheme := V.toScheme, point := v, toBase := gX, etale_toBase := hgXetale,
      map_point := hgXv }
  have hsmoothm : SmoothOfRelativeDimension n hm :=
    smoothOfRelativeDimension_etale_comp n W.toBase hY
  have hNelem : N.IsElementary := by
    rw [EtaleNeighborhood.isElementary_iff]
    change IsIso (gX.residueFieldMap v)
    have h₁ : ∀ z : ↥X₀, IsIso (ι.residueFieldMap z) := fun _ => inferInstance
    rw [hgX, Scheme.residueFieldMap_comp (f := V.ι ≫ pullback.fst π₀ W.toBase) ι v]
    exact IsIso.comp_isIso' (h₁ _) hvres
  have hpre : {z : V.toScheme | π z = π v} = {v} := by
    ext z
    change π z = π v ↔ z = v
    exact ⟨fun hz => hvuniq z (hz.trans hv), fun hz => hz ▸ rfl⟩
  have hsquare : gX ≫ f = π ≫ hm := by
    rw [hgX, hπ, hhm]
    simp only [Category.assoc, hsq, pullback.condition_assoc]
  have hWtoBase : W.toBase (π v) = π₀ x₀ := by rw [hv]; exact W.map_point
  have hym : hm (π v) = f x := by
    change hY (W.toBase (π v)) = f x
    rwa [hWtoBase]
  refine ⟨W.scheme, hm, N, π, hsmoothm, hNelem, hVfin, hpre, hsquare, ⟨hym, ?_⟩, ?_⟩
  · -- the purely transcendental residue field extension
    have _ : IsIso W.residueFieldMap := hWelem
    set E : ↥(Y₀.residueField (π₀ x₀)) ≃+* ↥(W.scheme.residueField (π v)) :=
      (asIso W.residueFieldMap ≪≫ W.scheme.residueFieldCongr hv.symm).commRingCatIsoToRingEquiv
    let inst₀ : Algebra ↥(S.residueField (f x)) ↥(Y₀.residueField (π₀ x₀)) :=
      (((S.residueFieldCongr hy₀).inv ≫ hY.residueFieldMap (π₀ x₀)).hom).toAlgebra
    let inst₁ : Algebra ↥(S.residueField (f x)) ↥(W.scheme.residueField (π v)) :=
      (((S.residueFieldCongr hym).inv ≫ hm.residueFieldMap (π v)).hom).toAlgebra
    have hcompat : ∀ z : ↥(S.residueField (f x)),
        E (@algebraMap _ _ _ _ inst₀ z) = @algebraMap _ _ _ _ inst₁ z := by
      intro z
      have hstep₁ := residueFieldCongr_hom_residueFieldMap hY hWtoBase.symm hy₀ hym z
      have hstep₂ := residueFieldCongr_hom_residueFieldMap W.toBase hv.symm W.map_point
        hWtoBase (hY.residueFieldMap (π₀ x₀) ((S.residueFieldCongr hy₀).inv z))
      have hfin : @algebraMap _ _ _ _ inst₁ z =
          W.toBase.residueFieldMap (π v)
            (hY.residueFieldMap (W.toBase (π v)) ((S.residueFieldCongr hym).inv z)) :=
        congrArg (fun m : S.residueField (hm (π v)) ⟶ W.scheme.residueField (π v) =>
          m ((S.residueFieldCongr hym).inv z))
            (Scheme.residueFieldMap_comp (f := W.toBase) hY (π v))
      change (W.scheme.residueFieldCongr hv.symm).hom
        (W.residueFieldMap (@algebraMap _ _ _ _ inst₀ z)) = _
      rw [EtaleNeighborhood.residueFieldMap_def]
      change (W.scheme.residueFieldCongr hv.symm).hom
        (W.toBase.residueFieldMap W.point ((Y₀.residueFieldCongr W.map_point).inv
          (hY.residueFieldMap (π₀ x₀) ((S.residueFieldCongr hy₀).inv z)))) = _
      rw [hstep₂, hfin]
      exact congrArg (fun u => W.toBase.residueFieldMap (π v) u) hstep₁
    exact CodexAIGC.Stacks.Flatness.purelyTranscendental_of_ringEquiv
      (.refl _) E (fun z => by simpa using (hcompat z).symm) hpt₀
  · -- the finite presentation clause
    intro hfp
    have _ : IsFinite π := hVfin
    have hcomp : LocallyOfFinitePresentation (π ≫ hm) := by
      rw [← hsquare]
      infer_instance
    have _ : Smooth hm := SmoothOfRelativeDimension.smooth n hm
    exact ⟨FinitePresentationComposition431.locallyOfFinitePresentation_of_comp π hm, inferInstance, inferInstance⟩


end CodexAIGC.Stacks.FiniteOverSmoothMain431

#print axioms CodexAIGC.Stacks.FiniteOverSmoothMain431.exists_finite_over_smooth_of_locallyOfFiniteType
