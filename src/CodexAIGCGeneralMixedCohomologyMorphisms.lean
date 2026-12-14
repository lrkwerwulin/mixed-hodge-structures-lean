import CodexAIGCGeneralMixedOriginalCohomologyNaturality
import CodexAIGCBifilteredHomologyMaps

/-! Prepared source3.18III non-sheaf specialization, derived from actual raw triple diagrams. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex.Hom
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {H G : GeneralCoefficientMixedHodgeComplex R} (f : Hom H G)

def cohomologyMixedMorphism (n : ℤ) :
    letI := H.cohomology_finite n
    letI := G.cohomology_finite n
    RationalizedCoefficientMixedHodgeMorphism (H.cohomologyMixed n) (G.cohomologyMixed n) := by
  letI := H.cohomology_finite n
  letI := G.cohomology_finite n
  refine
    { linear := (HomologicalComplex.homologyMap f.source n).hom
      weight_preserves := ?_
      hodge_preserves := ?_ }
  · intro k
    rintro y ⟨x,hx,rfl⟩
    change G.rationalizedCohomologyEquiv n
      ((HomologicalComplex.homologyMap f.source n).hom.baseChange
        (CanonicalRationalization.Carrier R) x) ∈
      (G.rationalized.weighted.cohomologyWeight n).step (k-n)
    rw [f.rationalizedCohomologyEquiv_naturality]
    exact f.rationalized.cohomologyLinear_preserves_weight n (k-n)
      ⟨H.rationalizedCohomologyEquiv n x,hx,rfl⟩
  · apply (RationalizedCoefficientMixedHodgeMorphism.hodge_preserves_iff_direct
      (H:=H.cohomologyMixed n) (G:=G.cohomologyMixed n)
      (HomologicalComplex.homologyMap f.source n).hom).mpr
    intro p
    rintro y ⟨x,hx,rfl⟩
    have hh : H.cohomologyNativeEquiv n x ∈
        (H.native.bifiltered.cohomologyFiltration n).step p := by
      rw [← H.cohomologyMixed_native_hodge_step n p]
      exact ⟨x,hx,rfl⟩
    have hg := BifilteredCochainComplex.actualHomologyMap_preserves
      (C:=H.native.bifiltered) (D:=G.native.bifiltered)
      f.native.chain f.native.filtration_preserves n p ⟨_,hh,rfl⟩
    change (HomologicalComplex.homologyMap f.native.toWeighted.chainMap n).hom
      (H.cohomologyNativeEquiv n x) ∈
        (G.native.bifiltered.cohomologyFiltration n).step p at hg
    rw [← f.native.toWeighted.cohomologyLinear_eq_homologyMap n,
      ← f.cohomologyNativeEquiv_naturality n x] at hg
    rw [← G.cohomologyMixed_native_hodge_step n p] at hg
    obtain ⟨z,hz,he⟩ := hg
    exact (G.cohomologyNativeEquiv n).injective he ▸ hz

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex.Hom