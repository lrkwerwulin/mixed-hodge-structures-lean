import CodexAIGCGenericCohomologyMaps
import CodexAIGCFilteredCohomologySplitting

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
variable {K : Type*} [Field K] (C : BifilteredCochainComplex K)

theorem cohomologyFiltration_eq_range_inclusion (p n : ℤ) :
    (C.cohomologyFiltration n).step p =
      LinearMap.range ((C.filtrationWeightedInclusion p).cohomologyLinear n) := by
  let f := C.filtrationWeightedInclusion p
  have h := f.cohomologyLinear_projection n
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    let z : (C.filtrationWeightedSubcomplex p).cochainCycles n :=
      ⟨⟨x.val,hx⟩,by
        change C.subcomplexDifferential p n (n+1) ⟨x.val,hx⟩ = 0
        apply Subtype.ext
        exact x.property⟩
    refine ⟨(C.filtrationWeightedSubcomplex p).cohomologyProjection n z,?_⟩
    exact LinearMap.congr_fun h z
  · rintro y ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := (C.filtrationWeightedSubcomplex p).cohomologyProjection_surjective n x
    refine ⟨f.cochainCyclesLinear n z,?_,?_⟩
    · exact z.val.property
    · exact (LinearMap.congr_fun h z).symm

end CodexAIGC.MixedHodge.BifilteredCochainComplex