import CodexAIGCMixedConeProjection
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification HomologicalComplex
namespace FilteredRationalCochainComplex
variable {C D : FilteredRationalCochainComplex.{u}}

/-- A local degree-changing three-term map transports the induced weight filtration
from preservation of its actual middle linear map. -/
theorem degreeMap_cohomology_preserves_weight {n m : ℤ}
    (f : HodgeFilteredRationalCochainComplex.DegreeMap C.hodgeOnly D.hodgeOnly n m)
    (a b : ℤ) (hW : ((C.weight n).step a).map f.shortMap.τ₂.hom ≤ (D.weight m).step b) :
    ((C.cohomologyWeight n).step a).map f.cohomologyLinear ≤ (D.cohomologyWeight m).step b := by
  rintro x ⟨y,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨f.cyclesLinear z,?_,?_⟩
  · exact hW ⟨z.val,hz,rfl⟩
  · exact (congrArg (fun l => l z) f.cohomologyLinear_projection).symm

end FilteredRationalCochainComplex
end CodexAIGC.MixedHodge
