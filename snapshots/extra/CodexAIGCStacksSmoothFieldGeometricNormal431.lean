import CodexAIGCStacksSmoothNormalSchemeAscent431
import CodexAIGCStacksGeometricallyNormalScheme431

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

/-- A scheme smooth over a field is normal. -/
theorem isNormal_of_smooth_over_field {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] : IsNormal X := by
  have : IsNormal (Spec (.of k)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)
  exact isNormal_of_smooth f


/-- The actual canonical field extension pullback is smooth over the same
field K, whose spectrum is normal. No regularity theorem is assumed. -/
private theorem isNormal_pullback_of_smooth_field
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f]
    (K : Type u) [Field K] [Algebra k K] :
    IsNormal (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}) := by
  have hsm : Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ‹Smooth f›
  exact @isNormal_of_smooth_over_field K _ _ (pullback.snd f _) hsm

/-- The complete original056T geometric-normality head, via actual smooth
ascent at every original field-extension stalk. -/
theorem isGeometricallyNormal_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] : IsGeometricallyNormal f := by
  intro x K _ _ x' hx'
  have hnormal : IsNormal
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}) :=
    isNormal_pullback_of_smooth_field f K
  exact (isNormal_iff_stalk_isNormalRing _).mp hnormal x'

end AlgebraicGeometry

#print axioms AlgebraicGeometry.isNormal_of_smooth_over_field
#print axioms AlgebraicGeometry.isGeometricallyNormal_of_smooth
