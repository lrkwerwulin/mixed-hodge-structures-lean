import CodexAIGCMetricMusicalInverseSmoothness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Prepared/unverified: positivity gives an actual musical equivalence in
arbitrary finite normed coordinates. Smoothness of its inverse is derived
locally, without imposing any inner-product structure on the model space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.LeviMetricSmoothness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma positive_bilinear_injective (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) : Function.Injective B := by
  intro u v huv
  by_contra hne
  have hzero : B (u-v) = 0 := by rw [map_sub, huv, sub_self]
  have hp := hpos (u-v) (sub_ne_zero.mpr hne)
  rw [hzero] at hp
  exact (lt_irrefl (0 : ℝ)) hp

def positiveBilinearMusicalEquiv (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
  ContinuousLinearEquiv.ofBijective B
    (LinearMap.ker_eq_bot.mpr (positive_bilinear_injective B hpos))
    (LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).finrank_eq]
        exact Subspace.dual_finrank_eq.symm)).mp (positive_bilinear_injective B hpos)))

@[simp] lemma positiveBilinearMusicalEquiv_coe (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) :
    (positiveBilinearMusicalEquiv B hpos : E →L[ℝ] (E →L[ℝ] ℝ)) = B := by
  exact ContinuousLinearEquiv.coe_ofBijective _ _ _

section Manifold
variable {X H M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ X H)

lemma positive_bilinear_inverse_contMDiffAt
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (x : M)
    (hpos : ∀ v, v ≠ 0 → 0 < B x v v)
    (hB : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B x) :
    ContMDiffAt I 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E) ∞
      (fun y => ContinuousLinearMap.inverse (B y)) x := by
  have hi := contDiffAt_map_inverse (n := ∞) (positiveBilinearMusicalEquiv (B x) hpos)
  rw [positiveBilinearMusicalEquiv_coe] at hi
  exact hi.comp_contMDiffAt (f := B) hB
end Manifold
end CodexAIGC.MixedHodge.LeviMetricSmoothness

