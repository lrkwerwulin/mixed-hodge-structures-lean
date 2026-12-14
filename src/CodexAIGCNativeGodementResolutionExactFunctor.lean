import CodexAIGCNativeGodementQuotientExactness
import CodexAIGCNativeGodementResolutionComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Actual: iterated actual Godement quotient functors, every actual
resolution-degree functor, and the actual resolution functor preserve
homology. No exactness of these outputs is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

instance quotientIter_preservesHomology (n : ℕ) :
    (quotientIterFunctor R X n).PreservesHomology := by
  induction n with
  | zero => change (𝟭 (SheafCategory R X)).PreservesHomology; infer_instance
  | succ n ih =>
    letI := ih
    letI : PreservesFiniteLimits (quotientIterFunctor R X n) :=
      (quotientIterFunctor R X n).preservesFiniteLimits_of_preservesHomology
    letI : PreservesFiniteColimits (quotientIterFunctor R X n) :=
      (quotientIterFunctor R X n).preservesFiniteColimits_of_preservesHomology
    letI : PreservesFiniteLimits (quotientFunctor R X) :=
      (quotientFunctor R X).preservesFiniteLimits_of_preservesHomology
    letI : PreservesFiniteColimits (quotientFunctor R X) :=
      (quotientFunctor R X).preservesFiniteColimits_of_preservesHomology
    change (quotientIterFunctor R X n ⋙ quotientFunctor R X).PreservesHomology
    infer_instance

instance degreeFunctor_preservesHomology (n : ℕ) :
    (degreeFunctor R X n).PreservesHomology := by
  letI : PreservesFiniteLimits (quotientIterFunctor R X n) :=
    (quotientIterFunctor R X n).preservesFiniteLimits_of_preservesHomology
  letI : PreservesFiniteColimits (quotientIterFunctor R X n) :=
    (quotientIterFunctor R X n).preservesFiniteColimits_of_preservesHomology
  letI : PreservesFiniteLimits (degreeZeroFunctor R X) :=
    (degreeZeroFunctor R X).preservesFiniteLimits_of_preservesHomology
  letI : PreservesFiniteColimits (degreeZeroFunctor R X) :=
    (degreeZeroFunctor R X).preservesFiniteColimits_of_preservesHomology
  unfold degreeFunctor
  infer_instance

instance resolutionFunctor_additive : (resolutionFunctor R X).Additive where
  map_add {A B} f g := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact CategoryTheory.Functor.map_add (degreeFunctor R X n) (f := f) (g := g)

instance resolutionFunctor_preservesHomology : (resolutionFunctor R X).PreservesHomology := by
  apply ((resolutionFunctor R X).exact_tfae.out 1 2).mp
  intro S hS
  apply HomologicalComplex.exact_of_degreewise_exact
  intro n
  change (S.map (degreeFunctor R X n)).Exact
  exact hS.map (degreeFunctor R X n)

end CodexAIGC.MixedHodge.NativeGodement

