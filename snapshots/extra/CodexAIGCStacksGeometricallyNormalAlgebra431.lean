import CodexAIGCStacksNormalRingCore431
import Mathlib.RingTheory.TensorProduct.Basic

/-!
Faithful fixed-c496 geometric-normal definitions and closed foundational proof slice.
Actual fields, test-field universe, canonical pullbacks, points, stalks and scalar maps remain original.
Source only; no native class alias between pointwise Stacks reducedness and native GeometricallyReduced.
-/

open CategoryTheory CategoryTheory.Limits

universe u v

open scoped TensorProduct

namespace Algebra
class IsGeometricallyNormal (k : Type u) (A : Type v) [Field k] [CommRing A]
    [Algebra k A] : Prop where
  /-- The base change of `A` to every field extension of `k` is a normal ring. -/
  isNormalRing_tensorProduct (k' : Type u) [Field k'] [Algebra k k'] : IsNormalRing (k' ⊗[k] A)

end Algebra

#print axioms Algebra.IsGeometricallyNormal
