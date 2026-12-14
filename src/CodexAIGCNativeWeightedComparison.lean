import CodexAIGCSourceLinearCoefficientComparisons
import CodexAIGCBoundedWeightedGradedRestriction
import CodexAIGCBifilteredWeightGradedComplex
import CodexAIGCNativeFilteredCochain
import CodexAIGCComparisonAppendArrow
import CodexAIGCComparisonMappedRealization

/-! Native complex GrW/F and the actual graded comparison of filtered
source-linear zigzags. Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory Comparison
structure BoundedNativeBifilteredCochain where
  bifiltered : BifilteredCochainComplex ℂ
  boundedBelow : ∃ N, bifiltered.complex.IsStrictlyGE N
namespace BoundedNativeBifilteredCochain

def toWeighted (C : BoundedNativeBifilteredCochain) : BoundedWeightedCochain ℂ where
  weighted := C.bifiltered.toWeightedCochainComplex
  boundedBelow := C.boundedBelow

def nativeGraded (C : BoundedNativeBifilteredCochain) (a : ℤ) : NativeFilteredCochain ℂ where
  complex := (C.bifiltered.weightGradedFiltered a).complex
  filtration := (C.bifiltered.weightGradedFiltered a).filtration
  filtration_preserves := (C.bifiltered.weightGradedFiltered a).filtration_preserves
  boundedBelow := by
    obtain ⟨N,hN⟩ := C.boundedBelow
    exact ⟨N,C.bifiltered.weightGradedFiltered_isStrictlyGE a N hN⟩
end BoundedNativeBifilteredCochain

namespace WeightedSourceComparison
variable {K : Type} [Field K] [Algebra K ℂ]
  (C : BoundedWeightedCochain K) (D : BoundedNativeBifilteredCochain)

abbrev Comparison := PseudoMorphism (BoundedWeightedCochain.filteredQuasiIso (K:=K))
  C (BoundedWeightedCochain.restrict (algebraMap K ℂ) D.toWeighted)

def graded (b : Comparison C D) (a : ℤ) :
    SourceLinearCoefficientPseudoMorphism (algebraMap K ℂ) (C.graded a)
      (D.nativeGraded a).toBounded := by
  let p := b.map (V:=BoundedCochain.quasiIso (ModuleCat K)) (BoundedWeightedCochain.gradedFunctor a)
    (fun g hg => hg a)
  let e := BoundedWeightedCochain.restrictedGradedComplexIso
    (algebraMap K ℂ) D.toWeighted a
  exact p.postcompose e.hom (by
    exact inferInstanceAs (QuasiIso e.hom))
end WeightedSourceComparison
end CodexAIGC.MixedHodge