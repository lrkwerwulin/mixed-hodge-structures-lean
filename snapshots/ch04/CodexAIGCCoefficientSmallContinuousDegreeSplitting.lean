import CodexAIGCSmallContinuousSingularChains
import Mathlib.Algebra.Category.ModuleCat.AB

/-! Actual small continuous simplex generators form a split submodule of
native chains over any ring. The retraction here is degreewise; it is not
claimed to commute with the differential. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial Classical
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [Ring R] {M : Type} [TopologicalSpace M]
  {J : Type} (U : J → Opens M)

abbrev coefficientSmallContinuousChain :=
  (smallContinuousSingularSet (M := M) U).chainComplex (ModuleCat.of R R)
abbrev coefficientContinuousChain :=
  (TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of R R)

def coefficientSmallContinuousInclusion :
    coefficientSmallContinuousChain R U ⟶ coefficientContinuousChain R (M := M) :=
  SSet.chainComplexMap (smallContinuousSingularInclusion U) (ModuleCat.of R R)

def coefficientSmallDegreeRetraction (n : ℕ) :
    (coefficientContinuousChain R (M := M)).X n ⟶
      (coefficientSmallContinuousChain R U).X n := by
  classical
  exact ((TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan
    (ModuleCat.of R R) n).desc
      (Cofan.mk _ (fun σ => if h : IsCoverSmall U (op (SimplexCategory.mk n)) σ then
        (smallContinuousSingularSet U).ιChainComplex (R := ModuleCat.of R R) ⟨σ,h⟩
        else 0))

lemma coefficientSmallDegreeRetraction_generator (n : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex (R := ModuleCat.of R R) σ ≫
      coefficientSmallDegreeRetraction R U n =
      if h : IsCoverSmall U (op (SimplexCategory.mk n)) σ then
        (smallContinuousSingularSet U).ιChainComplex (R := ModuleCat.of R R) ⟨σ,h⟩ else 0 := by
  classical
  exact ((TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan
    (ModuleCat.of R R) n).fac _ ⟨σ⟩

lemma coefficientSmallDegreeRetraction_leftInverse (n : ℕ) :
    (coefficientSmallContinuousInclusion R U).f n ≫
      coefficientSmallDegreeRetraction R U n = 𝟙 _ := by
  classical
  apply SSet.chainComplex_hom_ext
  intro σ
  change (smallContinuousSingularSet U).ιChainComplex (R := ModuleCat.of R R) σ ≫
    (SSet.chainComplexMap (smallContinuousSingularInclusion U) (ModuleCat.of R R)).f n ≫
      coefficientSmallDegreeRetraction R U n = _
  rw [←Category.assoc,SSet.ι_chainComplexMap_f]
  change (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex (R := ModuleCat.of R R) σ.1 ≫
    coefficientSmallDegreeRetraction R U n = _
  rw [coefficientSmallDegreeRetraction_generator,dif_pos σ.2]
  simp only [Category.comp_id]
  rfl

end CodexAIGC.MixedHodge.ContinuousSingular


