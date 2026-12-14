import CodexAIGCStacksSmoothFieldGeometricNormal431
import CodexAIGCStacksNormalMorphismCore431
import Mathlib.AlgebraicGeometry.Morphisms.Flat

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

namespace AlgebraicGeometry.Scheme.Hom

/-- **Stacks Project, Tag 056W.** A smooth morphism of schemes is normal: it is flat at every
point and all of its fibres are geometrically normal. -/
theorem isNormal_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] : f.IsNormal := by
  intro x
  refine ⟨(Flat.iff_flat_stalkMap f).mp inferInstance x, ?_⟩
  have hsm : Smooth (f.fiberToSpecResidueField (f.base x)) := by
    change Smooth (pullback.snd f (Y.fromSpecResidueField (f.base x)))
    exact MorphismProperty.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback f (Y.fromSpecResidueField (f.base x))) ‹Smooth f›
  exact (@isGeometricallyNormal_of_smooth _ _ _ _ hsm) (f.asFiber x)

end AlgebraicGeometry.Scheme.Hom

#print axioms AlgebraicGeometry.Scheme.Hom.isNormal_of_smooth
