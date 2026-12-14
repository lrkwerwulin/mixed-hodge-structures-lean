import CodexAIGCSpectralConvergence
import Mathlib.RingTheory.Finiteness.Finsupp
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge

/-- A bounded filtration whose genuine graded pieces are finite has finite ambient space. -/
theorem finiteDimensional_of_bounded_graded {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (W : IncreasingFiltration K V)
    (hG : ∀ a : ℤ, FiniteDimensional K (W.Graded a)) : FiniteDimensional K V := by
  obtain ⟨a,b,ha,hb⟩ := W.bounded
  have hs (k : ℤ) (hk : a ≤ k) : FiniteDimensional K (W.step k) := by
    induction k,hk using Int.leInduction with
    | base => rw [ha]; infer_instance
    | succ k hk ih =>
      letI := ih
      let e := Submodule.comapSubtypeEquivOfLe (W.monotone (show k ≤ k+1 by omega))
      have he : FiniteDimensional K ((W.step k).comap (W.step (k+1)).subtype) :=
        FiniteDimensional.of_injective e.toLinearMap e.injective
      letI := he
      have hg : FiniteDimensional K
          ((W.step (k+1)) ⧸ ((W.step k).comap (W.step (k+1)).subtype)) := by
        have hh := hG (k+1)
        change FiniteDimensional K ((W.step (k+1)) ⧸
          ((W.step (k+1-1)).comap (W.step (k+1)).subtype)) at hh
        rw [show k+1-1=k from by omega] at hh
        exact hh
      letI := hg
      exact Module.Finite.of_submodule_quotient ((W.step k).comap (W.step (k+1)).subtype)
  have htop : W.step (max a b) = ⊤ := top_unique (by
    rw [← hb]; exact W.monotone (le_max_right _ _))
  have hf := hs (max a b) (le_max_left _ _)
  rw [htop] at hf
  letI := hf
  exact FiniteDimensional.of_injective (Submodule.topEquiv : (⊤ : Submodule K V) ≃ₗ[K] V).symm.toLinearMap
    (Submodule.topEquiv : (⊤ : Submodule K V) ≃ₗ[K] V).symm.injective

namespace FilteredRationalCochainComplex
variable (C : FilteredRationalCochainComplex.{u})

/-- Page finiteness is inherited through the actual page-cohomology recursion. -/
theorem spectralPage_finiteDimensional_of_gradedCohomology
    (hG : ∀ a n : ℤ, FiniteDimensional ℚ ((C.weightGraded a).homology n))
    (r : ℕ) (a n : ℤ) : FiniteDimensional ℚ (C.SpectralPage (r+1) a n) := by
  induction r generalizing a n with
  | zero =>
    letI := hG a n
    exact FiniteDimensional.of_injective (C.eOneComplexHomologyIso a n).toLinearEquiv.toLinearMap
      (C.eOneComplexHomologyIso a n).toLinearEquiv.injective
  | succ r ih =>
    letI := ih a n
    have hf : FiniteDimensional ℚ (C.PageCohomology (r+1) a n) := inferInstance
    letI := hf
    exact FiniteDimensional.of_injective (C.nextPageEquiv (r+1) a n).toLinearMap
      (C.nextPageEquiv (r+1) a n).injective

/-- Genuine total mathlib homology is finite from degreewise bounded W and finite E1.
No degeneration, mixedness or finite-dimensional terms are assumed. -/
theorem cohomology_finiteDimensional_of_gradedCohomology
    (hG : ∀ a n : ℤ, FiniteDimensional ℚ ((C.weightGraded a).homology n))
    (n : ℤ) : FiniteDimensional ℚ (C.complex.homology n) := by
  apply finiteDimensional_of_bounded_graded (C.cohomologyWeight n)
  intro a
  obtain ⟨R,hR⟩ := C.eventually_stable a n
  obtain ⟨hZ,hB⟩ := hR (R+1) (by omega)
  letI := C.spectralPage_finiteDimensional_of_gradedCohomology hG R a n
  exact FiniteDimensional.of_injective (C.pageGradedHomologyEquiv (R+1) a n hZ hB).symm.toLinearMap
    (C.pageGradedHomologyEquiv (R+1) a n hZ hB).symm.injective

end FilteredRationalCochainComplex
end CodexAIGC.MixedHodge


