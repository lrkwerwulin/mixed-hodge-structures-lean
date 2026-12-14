import CodexAIGCNativeTateGradedPeriodFiltration
import CodexAIGCLiteralTateGradedDictionary

/-! Prepared, unverified: the genuine K-linear graded Hn basis dictionary
is exactly the composition of the two canonical graded chain dictionaries. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RationalTateTensor
open CategoryTheory
variable {K : Type} [Field K] [Algebra ℚ K]

theorem gradedCohomologyBasisIso_hom (C : BoundedWeightedCochain K) (k a n : ℤ) :
    (gradedCohomologyBasisIso C k a n).hom =
      HomologicalComplex.homologyMap ((boundedBasisIso C k).hom.weightGradedMap a) n ≫
      HomologicalComplex.homologyMap (C.weighted.weightReindexGradedIso (2*k) a).hom n := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℤ) n
  change H.map (((boundedBasisIso C k).hom.weightGradedMap a) ≫
    (C.weighted.weightReindexGradedIso (2*k) a).hom) =
      H.map ((boundedBasisIso C k).hom.weightGradedMap a) ≫
      H.map (C.weighted.weightReindexGradedIso (2*k) a).hom
  exact H.map_comp _ _

end CodexAIGC.MixedHodge.RationalTateTensor
