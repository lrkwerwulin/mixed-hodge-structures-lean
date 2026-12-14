import CodexAIGCGradedFiltrationNaturality
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
variable {K : Type v} [Field K] (C : BifilteredCochainComplex.{u} K)

def gradedInductivePageDifferential (p : ℤ) (r : ℕ) (hcurrent : C.PageDifferentialStrict r) (a n : ℤ) :
    GradedQuotient ((C.pageInductiveFiltration r a n).step p)
      ((C.pageInductiveFiltration r a n).step (p+1)) →ₗ[K]
    GradedQuotient ((C.pageInductiveFiltration r (a-(r:ℤ)) (n+1)).step p)
      ((C.pageInductiveFiltration r (a-(r:ℤ)) (n+1)).step (p+1)) :=
  gradedMap _ _ _ _ (C.toWeightedCochainComplex.spectralDifferential r a n)
    (fun x hx => by
      have hm := show C.toWeightedCochainComplex.spectralDifferential r a n x ∈
        ((C.pageInductiveFiltration r a n).step p).map
          (C.toWeightedCochainComplex.spectralDifferential r a n) from ⟨x,hx,rfl⟩
      rw [hcurrent a n p] at hm
      exact hm.2)
    (fun x hx => by
      have hm := show C.toWeightedCochainComplex.spectralDifferential r a n x ∈
        ((C.pageInductiveFiltration r a n).step (p+1)).map
          (C.toWeightedCochainComplex.spectralDifferential r a n) from ⟨x,hx,rfl⟩
      rw [hcurrent a n (p+1)] at hm
      exact hm.2)

/-- The canonical Gr_F page comparison intertwines the actual r-th differentials. -/
theorem gradedFiltrationPageEquiv_differential (p : ℤ) (r : ℕ)
    (hprior : ∀ s < r, C.PageDifferentialStrict s) (hcurrent : C.PageDifferentialStrict r) (a n : ℤ) :
    (C.gradedFiltrationPageEquiv p r hprior (a-(r:ℤ)) (n+1)).toLinearMap.comp
      (C.gradedInductivePageDifferential p r hcurrent a n)=
    ((C.gradedFiltrationComplex p).spectralDifferential r a n).comp
      (C.gradedFiltrationPageEquiv p r hprior a n).toLinearMap := by
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := (relativeSubspace ((C.pageInductiveFiltration r a n).step p)
    ((C.pageInductiveFiltration r a n).step (p+1))).mkQ_surjective z
  obtain ⟨x,rfl⟩ := (C.subcomplexPageEquiv p r hprior a n).surjective v
  have hn := congrArg (fun f => f x) ((C.filtrationWeightedInclusion p).spectralMap_differential r a n)
  have he : (numeratorMap ((C.pageInductiveFiltration r a n).step p)
      ((C.pageInductiveFiltration r (a-(r:ℤ)) (n+1)).step p)
      (C.toWeightedCochainComplex.spectralDifferential r a n)
      (fun x hx => by
        have hm := show C.toWeightedCochainComplex.spectralDifferential r a n x ∈
          ((C.pageInductiveFiltration r a n).step p).map
            (C.toWeightedCochainComplex.spectralDifferential r a n) from ⟨x,hx,rfl⟩
        rw [hcurrent a n p] at hm
        exact hm.2)) (C.subcomplexPageEquiv p r hprior a n x)=
      C.subcomplexPageEquiv p r hprior (a-(r:ℤ)) (n+1)
        ((C.filtrationWeightedSubcomplex p).spectralDifferential r a n x) := by
    apply Subtype.ext
    exact hn
  change C.gradedFiltrationPageEquiv p r hprior (a-(r:ℤ)) (n+1)
    (gradedClass _ _ (numeratorMap _ _ _ _ (C.subcomplexPageEquiv p r hprior a n x)))=
      (C.gradedFiltrationComplex p).spectralDifferential r a n
        (C.gradedFiltrationPageEquiv p r hprior a n (gradedClass _ _ (C.subcomplexPageEquiv p r hprior a n x)))
  rw [he,C.gradedFiltrationPageEquiv_projection,C.gradedFiltrationPageEquiv_projection]
  exact (congrArg (fun f => f x) ((C.gradedFiltrationProjection p).spectralMap_differential r a n)).symm

end CodexAIGC.MixedHodge.BifilteredCochainComplex
