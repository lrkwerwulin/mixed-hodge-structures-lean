import CodexAIGCGenericComparisonCohomologyWeights
import CodexAIGCGenericCohomologyWeightGradedFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K]

theorem weightedCohomologyFunctor_preserves_step {C D : BoundedWeightedCochain K}
    (f : C ⟶ D) (a n : ℤ) :
    ((C.weighted.cohomologyWeight n).step a).map ((weightedCohomologyFunctor n).map f).hom ≤
      (D.weighted.cohomologyWeight n).step a := by
  rw [weightedCohomologyFunctor_map]
  exact f.cohomologyLinear_preserves_weight n a

def cohomologyWeightNumeratorFunctor (a n : ℤ) : BoundedWeightedCochain K ⥤ ModuleCat K where
  obj C := ModuleCat.of K ((C.weighted.cohomologyWeight n).step a)
  map {C D} f := ModuleCat.ofHom (numeratorMap ((C.weighted.cohomologyWeight n).step a)
    ((D.weighted.cohomologyWeight n).step a) ((weightedCohomologyFunctor n).map f).hom
    (fun x hx => weightedCohomologyFunctor_preserves_step f a n ⟨x,hx,rfl⟩))
  map_id C := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((weightedCohomologyFunctor n).map (𝟙 C)).hom x.val = x.val
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {C D E} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((weightedCohomologyFunctor n).map (f ≫ g)).hom x.val =
      ((weightedCohomologyFunctor n).map g).hom (((weightedCohomologyFunctor n).map f).hom x.val)
    rw [CategoryTheory.Functor.map_comp]
    rfl

theorem filteredQuasiIso_inverted_cohomologyWeightNumerator (a n : ℤ) :
    (filteredQuasiIso (K:=K)).IsInvertedBy (cohomologyWeightNumeratorFunctor a n) := by
  intro C D f hf
  letI := filteredQuasiIso_inverted_weightedCohomology n f hf
  have hinj := (asIso ((weightedCohomologyFunctor n).map f)).toLinearEquiv.injective
  have hstrict : ((C.weighted.cohomologyWeight n).step a).map
      ((weightedCohomologyFunctor n).map f).hom = (D.weighted.cohomologyWeight n).step a := by
    rw [weightedCohomologyFunctor_map]
    exact (filteredQuasiIso_cohomology_bijective_strict f hf n).2 a
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply hinj
    exact congrArg Subtype.val hxy
  · intro y
    have hy : y.val ∈ ((C.weighted.cohomologyWeight n).step a).map
        ((weightedCohomologyFunctor n).map f).hom := by
      rw [hstrict]
      exact y.property
    obtain ⟨x,hx,hxy⟩ := hy
    refine ⟨⟨x,hx⟩,?_⟩
    exact Subtype.ext hxy

end CodexAIGC.MixedHodge.BoundedWeightedCochain