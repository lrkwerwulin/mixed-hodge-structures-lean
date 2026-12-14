import CodexAIGCGenericSpectralFiltrations

/-! Prepared, unverified: every actual spectral differential preserves the
direct filtration, by the original F-preservation on representatives. No
strictness, finite dimensionality or Hodge-complex condition is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
universe u v
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

theorem spectralDifferential_direct_filtration_preserves (r : ℕ) (a n p : ℤ) :
    ((C.pageDirectFiltration r a n).step p).map
      (C.toWeightedCochainComplex.spectralDifferential r a n) ≤
        (C.pageDirectFiltration r (a-(r:ℤ)) (n+1)).step p := by
  rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨⟨(C.complex.d n (n+1)).hom x.val,
    C.toWeightedCochainComplex.differential_preserves_spectralCycles r a n x.val x.property⟩,
      ?_,rfl⟩
  exact C.filtration_preserves n (n+1) p ⟨x.val,hx,rfl⟩

/-- The actual incoming differential preserves the induced direct filtration,
without arithmetic transport between spectral-page carriers. -/
theorem spectralIncoming_direct_filtration_preserves (r : ℕ) (a n p : ℤ) :
    ((C.pageDirectFiltration r (a+(r:ℤ)) (n-1)).step p).map
      (C.toWeightedCochainComplex.spectralIncoming r a n) ≤
        (C.pageDirectFiltration r a n).step p := by
  rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨⟨(C.complex.d (n-1) n).hom x.val,
    C.toWeightedCochainComplex.incoming_preserves_cycles r a n x.val x.property⟩,
      ?_,rfl⟩
  exact C.filtration_preserves (n-1) n p ⟨x.val,hx,rfl⟩
end CodexAIGC.MixedHodge.BifilteredCochainComplex