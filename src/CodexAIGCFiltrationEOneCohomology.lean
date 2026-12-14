import CodexAIGCFiltrationSpectralStability
import CodexAIGCFilteredCohomologySplitting
import CodexAIGCSpectralScalarNaturality

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
variable {K : Type*} [Field K] (C : BifilteredCochainComplex K)

theorem filtrationSpectral_cohomology_step (p n : ℤ) :
    (C.filtrationSpectralComplex.cohomologyWeight n).step (-p) =
      (C.cohomologyFiltration n).step p := by
  change (((C.filtration n).step (-(-p))).comap
    (C.filtrationSpectralComplex.cochainCycles n).subtype).map
      (C.filtrationSpectralComplex.cohomologyProjection n) = _
  rw [neg_neg]
  rfl

theorem filtrationSpectral_cohomology_predecessor_step (p n : ℤ) :
    (C.filtrationSpectralComplex.cohomologyWeight n).step (-p-1) =
      (C.cohomologyFiltration n).step (p+1) := by
  change (((C.filtration n).step (-(-p-1))).comap
    (C.filtrationSpectralComplex.cochainCycles n).subtype).map
      (C.filtrationSpectralComplex.cohomologyProjection n) = _
  rw [show -(-p-1)=p+1 by omega]
  rfl

def filtrationEOneCohomologyEquiv (hstrict : ∀ r, C.PageDifferentialStrict r) (p n : ℤ) :
    C.filtrationSpectralComplex.SpectralPage 1 (-p) n ≃ₗ[K]
      GradedQuotient ((C.cohomologyFiltration n).step p) ((C.cohomologyFiltration n).step (p+1)) := by
  let hs := C.filtrationSpectralComplex.eventually_stable (-p) n
  let N := Classical.choose hs
  have hN := Classical.choose_spec hs
  obtain ⟨hZ,hB⟩ := hN (N+1) (by omega)
  exact (C.filtrationSpectralPageEquivEOne hstrict N (-p) n).symm.trans
    ((C.filtrationSpectralComplex.pageGradedHomologyEquiv (N+1) (-p) n hZ hB).trans
      (subspacePairCast _ _ _ _ (C.filtrationSpectral_cohomology_step p n)
        (C.filtrationSpectral_cohomology_predecessor_step p n)))

end CodexAIGC.MixedHodge.BifilteredCochainComplex
