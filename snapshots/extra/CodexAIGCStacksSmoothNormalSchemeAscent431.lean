import CodexAIGCStacksNormalSchemeCore431
import CodexAIGCStacksSmoothNormal431
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty

/-!
SPDX-License-Identifier: Apache-2.0

Actual general smooth-normal ascent and original056W normal morphisms.
The original arbitrary schemes, affine section rings, appTop algebra maps,
open covers, pullbacks and fibre points are preserved. No domain, Noetherian,
regularity, Serre or desired-normality premise is added to the original
mathematical statements. The general normal-ring producer is a required
source parent; its independence review must complete before this draft is
frozen. The all-field geometric-normal result uses the actual038M stalk
definition with the original field-action universe.

Source only: no Lean/native run, scanner, Cache, staging or acceptance.
No general geometric-normal TFAE, regular-scheme result, faithful-flat
descent or normality-locality site instance is claimed ported here.
This does not discharge055W or complete057J/057K or the full chapter.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The global sections of a normal affine scheme form a normal ring. This is the direction
`1 → 2` of `AlgebraicGeometry.isNormal_tfae` read at the affine open `⊤`. -/
theorem isNormalRing_appTop_of_isNormal (X : Scheme.{u}) [IsAffine X] [IsNormal X] :
    IsNormalRing Γ(X, ⊤) := by
  have h : IsNormal X ↔ ∀ U : X.affineOpens, IsNormalRing Γ(X, U) :=
    (isNormal_tfae X).out 0 1
  exact h.mp ‹IsNormal X› ⟨⊤, isAffineOpen_top X⟩

/-- An affine scheme whose global sections form a normal ring is normal. This is the direction
`3 → 1` of `AlgebraicGeometry.isNormal_tfae` at the one-member affine open cover `{⊤}`. -/
theorem isNormal_of_isNormalRing_appTop {X : Scheme.{u}} [IsAffine X]
    (hX : IsNormalRing Γ(X, ⊤)) : IsNormal X := by
  have h : IsNormal X ↔
      ∃ (I : Type u) (U : I → X.affineOpens),
        IsOpenCover (fun i ↦ (U i : X.Opens)) ∧ ∀ i, IsNormalRing Γ(X, U i) :=
    (isNormal_tfae X).out 0 2
  exact h.mpr ⟨PUnit, fun _ => ⟨⊤, isAffineOpen_top X⟩, IsOpenCover.mk (by simp), fun _ => hX⟩

/-- **Normality is local on an open cover.** A scheme covered by normal schemes along open
immersions is normal.

This is the direction `4 → 1` of `AlgebraicGeometry.isNormal_tfae`, with the members of the
cover replaced by their open ranges. -/
theorem IsNormal.of_openCover {X : Scheme.{u}} (𝒰 : Scheme.OpenCover.{u} X)
    (h𝒰 : ∀ i, IsNormal (𝒰.X i)) : IsNormal X := by
  have h : IsNormal X ↔
      ∃ (I : Type u) (U : I → X.Opens), IsOpenCover U ∧ ∀ i, IsNormal (U i).toScheme :=
    (isNormal_tfae X).out 0 3
  exact h.mpr ⟨𝒰.I₀, fun i => (𝒰.f i).opensRange, 𝒰.isOpenCover_opensRange,
    fun i => @isNormal_of_iso _ _ (𝒰.f i).isoOpensRange.symm (h𝒰 i)⟩

/-- **A scheme smooth over a normal affine scheme is normal.** On an affine open of the source
the sections form a smooth algebra over the global sections of the target, which are a normal
ring, so Stacks 033C applies; normality is local on the source.

This is the affine-target case of `AlgebraicGeometry.isNormal_of_smooth`, and the companion of
`AlgebraicGeometry.isReduced_of_smooth_of_isAffine`. -/
theorem isNormal_of_smooth_of_isAffine {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsAffine Y]
    [IsNormal Y] : IsNormal X := by
  refine IsNormal.of_openCover X.affineCover fun i => ?_
  let : Algebra Γ(Y, ⊤) Γ(X.affineCover.X i, ⊤) := (X.affineCover.f i ≫ f).appTop.hom.toAlgebra
  have : Algebra.Smooth Γ(Y, ⊤) Γ(X.affineCover.X i, ⊤) :=
    (HasRingHomProperty.appTop @Smooth (X.affineCover.f i ≫ f)
      (HasRingHomProperty.comp_of_isOpenImmersion @Smooth (X.affineCover.f i) f ‹_›)).toAlgebra
  exact isNormal_of_isNormalRing_appTop
    (Algebra.isNormalRing_of_smooth Γ(Y, ⊤) Γ(X.affineCover.X i, ⊤)
      (isNormalRing_appTop_of_isNormal Y))

/-- **Stacks 033C for schemes.** The source of a smooth morphism with normal target is normal.

The affine-target case is `AlgebraicGeometry.isNormal_of_smooth_of_isAffine`; the general case
follows by base change along an affine open cover of the target, which is an open cover of the
source. -/
theorem isNormal_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsNormal Y] :
    IsNormal X := by
  let 𝒰 := Y.affineOpenCover.openCover
  refine IsNormal.of_openCover (𝒰.pullback₁ f) fun i => ?_
  have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
  have hnorm : IsNormal (𝒰.X i) := isNormal_of_iso (𝒰.f i).isoOpensRange
  have hs : Smooth (pullback.snd f (𝒰.f i)) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback f (𝒰.f i))
      ‹Smooth f›
  exact @isNormal_of_smooth_of_isAffine _ _ (pullback.snd f (𝒰.f i)) hs
    (inferInstanceAs (IsAffine (Spec _))) hnorm

/-- The source of an étale morphism with normal target is normal, an étale morphism being
smooth. -/
theorem isNormal_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] [IsNormal Y] :
    IsNormal X :=
  isNormal_of_smooth f

end AlgebraicGeometry

#print axioms AlgebraicGeometry.isNormalRing_appTop_of_isNormal
#print axioms AlgebraicGeometry.isNormal_of_isNormalRing_appTop
#print axioms AlgebraicGeometry.IsNormal.of_openCover
#print axioms AlgebraicGeometry.isNormal_of_smooth_of_isAffine
#print axioms AlgebraicGeometry.isNormal_of_smooth
#print axioms AlgebraicGeometry.isNormal_of_etale
