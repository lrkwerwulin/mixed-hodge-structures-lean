import CodexAIGCStacksNormalSchemeCore431
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
Faithful fixed-c496 geometric-normal definitions and closed foundational proof slice.
Actual fields, test-field universe, canonical pullbacks, points, stalks and scalar maps remain original.
Source only; no native class alias between pointwise Stacks reducedness and native GeometricallyReduced.
-/

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}
def IsGeometricallyNormalAt (f : X ⟶ Spec (.of k)) (x : X) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K]
    (x' : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})),
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base x' = x →
      IsNormalRing
        ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.stalk x')

/-- A scheme over `k` is geometrically normal if it is geometrically normal at every point. -/

def IsGeometricallyNormal (f : X ⟶ Spec (.of k)) : Prop :=
  ∀ x : X, IsGeometricallyNormalAt f x

/-- The defining condition for geometric normality at a point. -/

theorem isGeometricallyNormalAt_iff (f : X ⟶ Spec (.of k)) (x : X) :
    IsGeometricallyNormalAt f x ↔
      ∀ (K : Type u) [Field K] [Algebra k K]
        (x' : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})),
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base x' = x →
          IsNormalRing
            ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.stalk x') :=
  Iff.rfl

/-- A scheme is geometrically normal exactly when it is geometrically normal at every point. -/

theorem isGeometricallyNormal_iff (f : X ⟶ Spec (.of k)) :
    IsGeometricallyNormal f ↔ ∀ x : X, IsGeometricallyNormalAt f x :=
  Iff.rfl

/-- Geometric normality implies geometric normality at each point. -/

theorem IsGeometricallyNormal.at {f : X ⟶ Spec (.of k)}
    (hf : IsGeometricallyNormal f) (x : X) : IsGeometricallyNormalAt f x :=
  hf x

lemma isNormal_iff_stalk_isNormalRing (Y : Scheme.{u}) :
    IsNormal Y ↔ ∀ y : Y, IsNormalRing (Y.presheaf.stalk y) := by
  constructor
  · intro h y
    have hy := (isNormal_iff_stalk_normal Y).mp h y
    have : IsDomain (Y.presheaf.stalk y) := hy.choose
    have : IsIntegrallyClosed (Y.presheaf.stalk y) := id hy.choose_spec
    exact IsNormalRing.of_isIntegrallyClosed _
  · refine fun h ↦ (isNormal_iff_stalk_normal Y).mpr fun y ↦ ?_
    obtain ⟨hD, hIC⟩ := (h y).of_isLocalRing
    exact ⟨hD, id hIC⟩

/-- Normality of a scheme transports along an isomorphism. -/

end AlgebraicGeometry

#print axioms AlgebraicGeometry.IsGeometricallyNormalAt
#print axioms AlgebraicGeometry.IsGeometricallyNormal
#print axioms AlgebraicGeometry.isGeometricallyNormalAt_iff
#print axioms AlgebraicGeometry.isGeometricallyNormal_iff
#print axioms AlgebraicGeometry.IsGeometricallyNormal.at
#print axioms AlgebraicGeometry.isNormal_iff_stalk_isNormalRing
