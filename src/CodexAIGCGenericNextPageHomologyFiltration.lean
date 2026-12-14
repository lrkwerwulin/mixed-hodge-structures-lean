import CodexAIGCGenericSpectralFiltrations

/-! The recursive spectral-page filtration is the actual induced
short-complex homology filtration under the canonical next-page isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
variable {K : Type} [Field K] (C : BifilteredCochainComplex K)

theorem nextPageHomologyIso_inductive_step (r : ℕ) (a n p : ℤ) :
    ((C.pageInductiveFiltration (r+1) a n).step p).map
      (C.toWeightedCochainComplex.nextPageHomologyIso r a n).toLinearEquiv.toLinearMap =
    (((C.pageInductiveFiltration r a n).step p).comap
      (C.toWeightedCochainComplex.pageShortComplex r a n).moduleCatLeftHomologyData.i.hom).map
        ((C.toWeightedCochainComplex.pageShortComplex r a n).moduleCatLeftHomologyData.π ≫
          (C.toWeightedCochainComplex.pageShortComplex r a n).moduleCatHomologyIso.inv).hom := by
  let e := C.toWeightedCochainComplex.nextPageEquiv r a n
  let A := (C.pageHomologyFiltration r a n (C.pageInductiveFiltration r a n)).step p
  let q := (C.toWeightedCochainComplex.pageShortComplex r a n).moduleCatHomologyIso
  change (A.comap e.toLinearMap).map
    (q.toLinearEquiv.symm.toLinearMap.comp e.toLinearMap) = _
  rw [Submodule.map_comp,Submodule.map_comap_eq_of_surjective e.surjective]
  exact (Submodule.map_comp _ _ _).symm

end CodexAIGC.MixedHodge.BifilteredCochainComplex
