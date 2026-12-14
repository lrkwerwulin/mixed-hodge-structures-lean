import CodexAIGCStacksGeometricallyNormalScheme431
import CodexAIGCStacksRingedSpaceFlatCore431
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
Faithful fixed-c496 geometric-normal definitions and closed foundational proof slice.
Actual fields, test-field universe, canonical pullbacks, points, stalks and scalar maps remain original.
Source only; no native class alias between pointwise Stacks reducedness and native GeometricallyReduced.
-/

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom
abbrev IsNormalAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Prop :=
  IsFlatAt f.toLRSHom.toShHom x ∧
    IsGeometricallyNormalAt (f.fiberToSpecResidueField (f x)) (f.asFiber x)

/-- A morphism of schemes is normal if it is normal at every point of its source. -/

abbrev IsNormal {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop := ∀ x : X, IsNormalAt f x

theorem fiberι_cast_asFiber {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) {y : Y} (hy : f x = y) :
    f.fiberι y (hy ▸ f.asFiber x) = x := by
  cases hy
  exact f.fiberι_asFiber x

/-- The fibre condition in the definition of a normal morphism, read at an arbitrary point of an
arbitrary fibre rather than at a point of the shape `f.asFiber x`. -/

private theorem isGeometricallyNormalAt_of_fiberι {X S : Scheme.{u}} (f : X ⟶ S)
    (hf : IsNormal f) (x : X) (s : S) (hx : f x = s) :
    ∀ y : f.fiber s, f.fiberι s y = x →
      IsGeometricallyNormalAt (f.fiberToSpecResidueField s) y := by
  cases hx
  intro y hy
  have hy' : y = f.asFiber x :=
    (f.fiberι (f x)).isEmbedding.injective (by simpa only [f.fiberι_asFiber] using hy)
  subst hy'
  exact (hf x).2

/-- **Stacks Project, Tag 0390.** Every fibre of a normal morphism is geometrically normal over
the residue field of its base point. -/

theorem IsNormal.isGeometricallyNormal_fiber {X S : Scheme.{u}} {f : X ⟶ S} (hf : IsNormal f)
    (s : S) : IsGeometricallyNormal (f.fiberToSpecResidueField s) := fun y ↦
  isGeometricallyNormalAt_of_fiberι f hf (f.fiberι s y) s (f.apply_fiberι s y) y rfl

/-- **Stacks Project, Tag 0391**, in the direction needed here: a normal morphism is flat. -/

theorem IsNormal.flat {X S : Scheme.{u}} {f : X ⟶ S} (hf : IsNormal f) : Flat f :=
  Flat.of_stalkMap f fun x ↦ show IsFlatAt f.toLRSHom.toShHom x from (hf x).1

/-- A normal morphism has geometrically reduced fibres. -/

end AlgebraicGeometry.Scheme.Hom

#print axioms AlgebraicGeometry.Scheme.Hom.IsNormalAt
#print axioms AlgebraicGeometry.Scheme.Hom.IsNormal
#print axioms AlgebraicGeometry.Scheme.Hom.fiberι_cast_asFiber
#print axioms AlgebraicGeometry.Scheme.Hom.IsNormal.isGeometricallyNormal_fiber
#print axioms AlgebraicGeometry.Scheme.Hom.IsNormal.flat
