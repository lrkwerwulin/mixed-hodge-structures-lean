import CodexAIGCGenericCohomologyWeightNumeratorFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K]

def cohomologyWeightInclusionNat (a n : ℤ) :
    cohomologyWeightNumeratorFunctor (K:=K) a n ⟶ weightedCohomologyFunctor n where
  app C := ModuleCat.ofHom ((C.weighted.cohomologyWeight n).step a).subtype
  naturality {C D} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

def cohomologyWeightProjectionNat (a n : ℤ) :
    cohomologyWeightNumeratorFunctor (K:=K) a n ⟶ cohomologyWeightGradedFunctor a n where
  app C := ModuleCat.ofHom (gradedClass ((C.weighted.cohomologyWeight n).step a)
    ((C.weighted.cohomologyWeight n).step (a-1)))
  naturality {C D} f := by
    rw [cohomologyWeightGradedFunctor_map]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change gradedClass ((D.weighted.cohomologyWeight n).step a)
      ((D.weighted.cohomologyWeight n).step (a-1))
      ⟨((weightedCohomologyFunctor n).map f).hom x.val,_⟩ =
      gradedClass ((D.weighted.cohomologyWeight n).step a)
        ((D.weighted.cohomologyWeight n).step (a-1)) ⟨f.cohomologyLinear n x.val,_⟩
    congr 1
    apply Subtype.ext
    exact congrArg (fun g => g.hom x.val) (weightedCohomologyFunctor_map f n)

theorem comparisonCohomology_numerator_value {C D : BoundedWeightedCochain K}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C D) (a n : ℤ)
    (x : (C.weighted.cohomologyWeight n).step a) :
    (b.realize (cohomologyWeightNumeratorFunctor a n)
      (filteredQuasiIso_inverted_cohomologyWeightNumerator a n) x).val =
    b.realize (weightedCohomologyFunctor n)
      (filteredQuasiIso_inverted_weightedCohomology n) x.val := by
  have h := b.realize_naturality (cohomologyWeightInclusionNat a n)
    (filteredQuasiIso_inverted_cohomologyWeightNumerator a n)
    (filteredQuasiIso_inverted_weightedCohomology n)
  exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) x).symm

theorem comparisonCohomology_graded_class {C D : BoundedWeightedCochain K}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C D) (a n : ℤ)
    (x : (C.weighted.cohomologyWeight n).step a) :
    b.realize (cohomologyWeightGradedFunctor a n)
      (filteredQuasiIso_inverted_cohomologyWeightGraded a n)
      (gradedClass ((C.weighted.cohomologyWeight n).step a)
        ((C.weighted.cohomologyWeight n).step (a-1)) x) =
    gradedClass ((D.weighted.cohomologyWeight n).step a)
      ((D.weighted.cohomologyWeight n).step (a-1))
      (b.realize (cohomologyWeightNumeratorFunctor a n)
        (filteredQuasiIso_inverted_cohomologyWeightNumerator a n) x) := by
  have h := b.realize_naturality (cohomologyWeightProjectionNat a n)
    (filteredQuasiIso_inverted_cohomologyWeightNumerator a n)
    (filteredQuasiIso_inverted_cohomologyWeightGraded a n)
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) x

end CodexAIGC.MixedHodge.BoundedWeightedCochain