import CodexAIGCNormalizedMixedHodgeTheorem
import CodexAIGCFilteredHomologyComparison
import Mathlib.Algebra.Homology.QuasiIso

/-! Book 3.19 in the normalized rational subcase: an ordinary quasi-isomorphism
of filtered complexes induces isomorphisms of actual cohomology mixed Hodge
structures. No bifiltered quasi-isomorphism hypothesis is imposed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
open CategoryTheory

def cohomologyIsoOfQuasiIsoAt {H J : NormalizedRationalMixedHodgeComplex.{u}}
    (f : H ⟶ J) (n : ℤ) [QuasiIsoAt f.chainMap n] :
    H.cohomologyObject n ≅ J.cohomologyObject n :=
  cohomologyIsoOfBijective f n (by
    rw [f.cohomologyLinear_eq_homologyMap n]
    exact (asIso (HomologicalComplex.homologyMap f.chainMap n)).toLinearEquiv.bijective)

def weakEquivalence : MorphismProperty NormalizedRationalMixedHodgeComplex.{u} :=
  fun _ _ f => QuasiIso f.chainMap

def cohomologyIsoOfWeakEquivalence {H J : NormalizedRationalMixedHodgeComplex.{u}}
    (f : H ⟶ J) (hf : weakEquivalence f) (n : ℤ) :
    H.cohomologyObject n ≅ J.cohomologyObject n := by
  letI : QuasiIso f.chainMap := hf
  exact cohomologyIsoOfQuasiIsoAt f n

theorem cohomologyIsoOfQuasiIsoAt_hom {H J : NormalizedRationalMixedHodgeComplex.{u}}
    (f : H ⟶ J) (n : ℤ) [QuasiIsoAt f.chainMap n] :
    (cohomologyIsoOfQuasiIsoAt f n).hom=(cohomologyFunctor n).map f := rfl

end CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
