import CodexAIGCNormalizedMixedHodgeTheorem
import CodexAIGCDeligneGradedComparison
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

/-- Actual complex W-page differentials vanish from E2, transported from Q. -/
theorem actualComplexHigherDifferential_eq_zero (r : ℕ) (hr : 2 ≤ r) (a n : ℤ) :
    H.filtered.toComplexBifiltered.toWeightedCochainComplex.spectralDifferential r a n=0 := by
  apply LinearMap.ext
  intro x
  apply (H.filtered.complexifiedPageEquiv r (a-(r:ℤ)) (n+1)).injective
  have h := congrArg (fun f => f x) (H.filtered.complexifiedPageEquiv_differential r a n)
  rw [H.higherDifferential_eq_zero r hr a n,LinearMap.baseChange_zero] at h
  simpa using h

/-- The actual quotient GrF differential is zero, rather than assumed zero. -/
theorem actualGradedInductiveHigherDifferential_eq_zero (p : ℤ) (r : ℕ) (hr : 2 ≤ r) (a n : ℤ) :
    H.filtered.toComplexBifiltered.gradedInductivePageDifferential p r
      (H.filtered.complexified_allPageStrictness H.allPageStrictness r) a n=0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (relativeSubspace
    ((H.filtered.toComplexBifiltered.pageInductiveFiltration r a n).step p)
    ((H.filtered.toComplexBifiltered.pageInductiveFiltration r a n).step (p+1))).mkQ_surjective z
  change gradedClass _ _ (numeratorMap _ _ _ _ x)=0
  have hz : numeratorMap
      ((H.filtered.toComplexBifiltered.pageInductiveFiltration r a n).step p)
      ((H.filtered.toComplexBifiltered.pageInductiveFiltration r (a-(r:ℤ)) (n+1)).step p)
      (H.filtered.toComplexBifiltered.toWeightedCochainComplex.spectralDifferential r a n)
      (fun y _ => by
        rw [H.actualComplexHigherDifferential_eq_zero r hr a n,LinearMap.zero_apply]
        exact Submodule.zero_mem _) x=0 := by
    apply Subtype.ext
    change H.filtered.toComplexBifiltered.toWeightedCochainComplex.spectralDifferential r a n x=0
    rw [H.actualComplexHigherDifferential_eq_zero r hr a n,LinearMap.zero_apply]
  rw [hz,map_zero]

/-- Peters--Steenbrink 3.18II(v), rational identity-comparison subcase:
the genuine W spectral sequence of GrF_p(K_C) has zero differentials for r≥2. -/
theorem actualGradedFHigherDifferential_eq_zero (p : ℤ) (r : ℕ) (hr : 2 ≤ r) (a n : ℤ) :
    (H.filtered.toComplexBifiltered.gradedFiltrationComplex p).spectralDifferential r a n=0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (H.filtered.actualGradedFiltrationPageEquiv H.allPageStrictness p r a n).surjective z
  have h := congrArg (fun f => f x)
    (H.filtered.toComplexBifiltered.gradedFiltrationPageEquiv_differential p r
      (fun s _ => H.filtered.complexified_allPageStrictness H.allPageStrictness s)
      (H.filtered.complexified_allPageStrictness H.allPageStrictness r) a n)
  rw [H.actualGradedInductiveHigherDifferential_eq_zero p r hr a n] at h
  simpa [FilteredRationalCochainComplex.actualGradedFiltrationPageEquiv] using h.symm

theorem actualGradedFHigherIncoming_eq_zero (p : ℤ) (r : ℕ) (hr : 2 ≤ r) (a n : ℤ) :
    (H.filtered.toComplexBifiltered.gradedFiltrationComplex p).spectralIncoming r a n=0 := by
  rw [WeightedCochainComplex.spectralIncoming_eq_differentialTo]
  unfold WeightedCochainComplex.spectralDifferentialTo
  rw [H.actualGradedFHigherDifferential_eq_zero p r hr,LinearMap.comp_zero]

/-- Actual pages of the GrF W-spectral sequence identify canonically with E2. -/
def actualGradedFPageEquivETwo (p : ℤ) : (m : ℕ) → (a n : ℤ) →
    (H.filtered.toComplexBifiltered.gradedFiltrationComplex p).SpectralPage (m+2) a n ≃ₗ[ℂ]
      (H.filtered.toComplexBifiltered.gradedFiltrationComplex p).SpectralPage 2 a n
  | 0,a,n => LinearEquiv.refl ℂ _
  | m+1,a,n =>
    ((H.filtered.toComplexBifiltered.gradedFiltrationComplex p).zeroNextPageEquiv (m+2) a n
      (H.actualGradedFHigherDifferential_eq_zero p (m+2) (by omega) a n)
      (H.actualGradedFHigherIncoming_eq_zero p (m+2) (by omega) a n)).trans
        (actualGradedFPageEquivETwo p m a n)

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge


