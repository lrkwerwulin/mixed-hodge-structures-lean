import CodexAIGCFinitePureGradedFullFaithful
import CodexAIGCMixedPureGrothendieckComparison
import Mathlib.CategoryTheory.Equivalence

/-! Rational-split all-weight pure Hodge structures as the full essential image
of the actual finite pure-family realization. The real-only weight splitting
of the broader literal Definition 2.1 is not asserted to descend to Q. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory

/-- Actual MHS isomorphic to a finite rational direct sum of pure weight pieces;
arrows are all actual MHS arrows between those objects. -/
abbrev RationalSplitPureCat := FinitePureGradedCat.splitFunctor.{u}.EssImageSubcategory

/-- Fullness was proved by vanishing of cross-weight maps, not postulated. -/
def finitePureRationalSplitEquivalence : FinitePureGradedCat.{u} ≌ RationalSplitPureCat.{u} :=
  FinitePureGradedCat.splitFunctor.toEssImage.asEquivalence

/-- K0 in the finite-family presentation of the equivalent rational-split pure category.
Its generators and exact relations are actual pure families and actual componentwise maps. -/
abbrev RationalSplitPureGrothendieckGroup := FinitePureGrothendieckGroup.{u}

def mixedRationalSplitPureK0Equiv : MixedGrothendieckGroup.{u} ≃+
    RationalSplitPureGrothendieckGroup.{u} := MixedGrothendieckGroup.finitePureK0Equiv

end CodexAIGC.MixedHodge
