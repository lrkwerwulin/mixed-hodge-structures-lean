import Mathlib.Geometry.RingedSpace.Basic
import Mathlib.Geometry.RingedSpace.Stalks
import Mathlib.RingTheory.RingHom.Flat

/-!
Faithful fixed-c496 geometric-normal definitions and closed foundational proof slice.
Actual fields, test-field universe, canonical pullbacks, points, stalks and scalar maps remain original.
Source only; no native class alias between pointwise Stacks reducedness and native GeometricallyReduced.
-/

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry
abbrev IsFlatAt {X Y : AlgebraicGeometry.RingedSpace.{u}} (f : X ⟶ Y) (x : X) :=
  (f.hom.stalkMap x).hom.Flat

/-- A morphism of ringed spaces is flat if it is flat at every point of its
source. -/

abbrev IsFlat {X Y : AlgebraicGeometry.RingedSpace.{u}} (f : X ⟶ Y) : Prop :=
  ∀ x, IsFlatAt f x

/-- An `O_X`-module is flat over `Y` at `x : X` if its stalk at `x`, regarded
as an `O_{Y,f(x)}`-module through the stalk map of `f`, is flat. -/

end AlgebraicGeometry

#print axioms AlgebraicGeometry.IsFlatAt
#print axioms AlgebraicGeometry.IsFlat
