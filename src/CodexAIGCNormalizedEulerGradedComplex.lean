import CodexAIGCNormalizedEulerE2Comparison

/-! The source (III-1) Euler summands are actual weight-graded-complex cohomology. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification
namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

def gradedComplexCohomologyObject (a n : ℤ) : MixedHodgeCat.{u} where
  carrier := (H.filtered.weightGraded a).homology n
  hodge := (H.gradedCohomologyPure a n).toMixed

def eOneGradedComplexMorphism (a n : ℤ) :
    PureHodgeMorphism (H.eOnePure a n) (H.gradedCohomologyPure a n) where
  linear := (H.filtered.eOneHomologyEquiv a n).toLinearMap
  preserves p := by
    change (((H.gradedCohomologyPure a n).hodge.step p).comap
      ((H.filtered.eOneHomologyEquiv a n).toLinearMap.baseChange ℂ)).map
        ((H.filtered.eOneHomologyEquiv a n).toLinearMap.baseChange ℂ) ≤ _
    exact Submodule.map_comap_le _ _

def eOneGradedComplexIso (a n : ℤ) :
    H.eOneMixedObject a n ≅ H.gradedComplexCohomologyObject a n :=
  MixedHodgeCat.isoOfBijective (H.eOneGradedComplexMorphism a n).toMixed
    (H.filtered.eOneHomologyEquiv a n).bijective

/-- A finite sum of the genuine pure Hodge structures on H^n(GrW_a C). -/
def gradedComplexEulerClass (S : H.FiniteEOneSupport) : MixedGrothendieckGroup.{u} :=
  ∑ i ∈ S.indices, eulerSign i.2 • MixedGrothendieckGroup.objectClass
    (H.gradedComplexCohomologyObject i.1 i.2)

 theorem eOneEulerClass_eq_gradedComplexEuler (S : H.FiniteEOneSupport) :
    H.eOneEulerClass S = H.gradedComplexEulerClass S := by
  unfold eOneEulerClass gradedComplexEulerClass
  apply Finset.sum_congr rfl
  intro i hi
  rw [MixedGrothendieckGroup.objectClass_iso (H.eOneGradedComplexIso i.1 i.2)]

 theorem gradedComplexCohomology_subsingleton_outside (S : H.FiniteEOneSupport)
    (a n : ℤ) (hi : (a,n) ∉ S.indices) :
    Subsingleton ((H.filtered.weightGraded a).homology n) := by
  letI := S.outside_zero a n hi
  exact ⟨fun x y => (H.filtered.eOneHomologyEquiv a n).symm.injective (Subsingleton.elim _ _)⟩

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
