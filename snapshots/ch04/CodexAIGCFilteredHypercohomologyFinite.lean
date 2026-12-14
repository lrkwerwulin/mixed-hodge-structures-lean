import CodexAIGCGodementSpectralEOne
import CodexAIGCGenericSpectralConvergence
import CodexAIGCSpectralFiniteness

/-! Finite hypercohomology of the actual bounded-below complex follows from
the finite hypercohomology of its weight quotients over any field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory HomologicalComplex

namespace CodexAIGC.FilteredHypercohomologyFinite

open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.NativeSheafFilteredComplexData MixedHodge.PetersSteenbrink.Ch04

theorem of_graded {K : Type} [Field K] {T : TopCat}
    (C : BoundedFiltered K T) (l : ℤ) [C.complex.IsStrictlyGE l]
    (hG : ∀ (a n : ℤ), FiniteDimensional K (hypercohomology K T (weightedGradedPlus C a) n))
    (k : ℤ) : FiniteDimensional K (hypercohomology K T ⟨C.complex, C.boundedBelow⟩ k) := by
  let G := (C.godementSectionsWeightedWithBound l).weighted
  have hPage (r : ℕ) (a n : ℤ) : FiniteDimensional K (G.SpectralPage (r + 1) a n) := by
    induction r generalizing a n with
    | zero =>
      letI := hG a n
      exact Module.Finite.equiv (GodementSpectralStepComparison.eOne C l a n).symm.toLinearEquiv
    | succ r ih =>
      letI := ih a n
      letI : FiniteDimensional K (G.PageCohomology (r + 1) a n) := inferInstance
      exact Module.Finite.equiv (G.nextPageEquiv (r + 1) a n).symm
  letI : FiniteDimensional K (G.complex.homology k) := by
    apply finiteDimensional_of_bounded_graded (G.cohomologyWeight k)
    intro a
    obtain ⟨r, hr⟩ := G.eventually_stable a k
    obtain ⟨hZ, hB⟩ := hr (r + 1) (by omega)
    letI := hPage r a k
    exact Module.Finite.equiv (G.pageGradedHomologyEquiv (r + 1) a k hZ hB)
  let P : CochainComplex.Plus (ModuleSheaf K T) := ⟨C.complex, C.boundedBelow⟩
  let e : hypercohomology K T P k ≅ G.complex.homology k :=
    nativeGodementHypercohomologyComputedIso K T P k
  exact Module.Finite.equiv e.symm.toLinearEquiv

end CodexAIGC.FilteredHypercohomologyFinite

#print axioms CodexAIGC.FilteredHypercohomologyFinite.of_graded
