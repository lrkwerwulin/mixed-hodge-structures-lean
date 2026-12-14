import CodexAIGCStacksNormalMorphismCore431
import Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-!
SPDX-License-Identifier: Apache-2.0

The two remaining actual geometric-reducedness results of fixed-c496
FiniteOverSmooth/NormalFibre. Both original full mathematical heads are
retained. GeometricallyReduced below is the native431 class, testing every
actual field-valued pullback. No pointwise Stacks reducedness predicate is
defined or assumed equivalent to it.

For a geometrically normal scheme over a field, each original canonical
field-extension pullback has normal stalks by038M. The actual scheme is
normal, hence reduced; an arbitrary pullback with that same scalar map is
reduced through its actual isoPullback. The native geometrically-commRing
criterion quantifies over every scalar action and supplies the full native
geometrically-reduced condition. The final theorem uses all original fibres
of the same normal morphism and the native fibrewise criterion.

No Noetherian, finite-type, desired-reducedness or scalar-compatibility
premise is added. Independent source review and native checking are pending;
this draft does not discharge055W or complete057J/057K or the chapter.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Original NormalFibre statement, proved with the complete native431
geometric condition rather than a pointwise reducedness alias. -/
theorem geometricallyReduced_of_isGeometricallyNormal {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (hf : IsGeometricallyNormal f) : GeometricallyReduced f := by
  refine ⟨?_⟩
  rw [geometrically_iff_of_commRing]
  intro K _ _ Z fst snd hpull
  letI : AlgebraicGeometry.IsNormal
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}) :=
    (isNormal_iff_stalk_isNormalRing _).2 fun z =>
      hf ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base z) K z rfl
  exact isReduced_of_isOpenImmersion hpull.isoPullback.hom

/-- A normal morphism has geometrically reduced fibres, with the original
native global geometric predicate and the original morphism. -/
theorem IsNormal.geometricallyReduced {X S : Scheme.{u}} {f : X ⟶ S} (hf : IsNormal f) :
    GeometricallyReduced f := by
  rw [GeometricallyReduced.eq_geometrically, geometrically_iff_forall_fiberToSpecResidueField]
  exact fun s ↦ (geometricallyReduced_of_isGeometricallyNormal _
    (hf.isGeometricallyNormal_fiber s)).geometrically_isReduced

end AlgebraicGeometry.Scheme.Hom

#print axioms AlgebraicGeometry.Scheme.Hom.geometricallyReduced_of_isGeometricallyNormal
#print axioms AlgebraicGeometry.Scheme.Hom.IsNormal.geometricallyReduced
