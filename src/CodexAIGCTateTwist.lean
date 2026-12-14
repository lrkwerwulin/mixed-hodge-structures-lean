import CodexAIGCMixedHodge

/-! Rational Tate reindexing, with purity derived from the original graded purity. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open Complexification

namespace IncreasingFiltration
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Reindexing identifies the actual subspace quotients, including the predecessor denominator. -/
def shiftGradedEquiv (W : IncreasingFiltration K V) (r n : ℤ) :
    (W.shift r).Graded n ≃ₗ[K] W.Graded (n + r) := by
  have h : n - 1 + r = n + r - 1 := by omega
  change GradedQuotient (W.step (n + r)) (W.step (n - 1 + r)) ≃ₗ[K]
    GradedQuotient (W.step (n + r)) (W.step (n + r - 1))
  rw [h]

end IncreasingFiltration

variable {V U : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] [Module ℚ U]

/-- A rational equivalence commutes with canonical conjugation after extension of scalars. -/
theorem conjSubmodule_comap_baseChangeEquiv (e : V ≃ₗ[ℚ] U)
    (P : Submodule ℂ (Carrier U)) :
    conjSubmodule (P.comap (e.baseChange ℚ ℂ V U).toLinearMap) =
      (conjSubmodule P).comap (e.baseChange ℚ ℂ V U).toLinearMap := by
  ext x
  simp only [mem_conjSubmodule, Submodule.mem_comap]
  rw [show (e.baseChange ℚ ℂ V U).toLinearMap = e.toLinearMap.baseChange ℂ from rfl,
    baseChange_conj]

namespace PureHodgeStructure
variable [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] {k : ℤ}

/-- Pull a pure structure back along a rational equivalence; opposedness is proved by scalar extension. -/
def transport (H : PureHodgeStructure U k) (e : V ≃ₗ[ℚ] U) :
    PureHodgeStructure V k where
  hodge := H.hodge.comap (e.baseChange ℚ ℂ V U).toLinearMap (e.baseChange ℚ ℂ V U).injective
  opposed := by
    intro p
    change IsCompl ((H.hodge.step p).comap (e.baseChange ℚ ℂ V U).toLinearMap)
      (conjSubmodule ((H.hodge.step (k - p + 1)).comap (e.baseChange ℚ ℂ V U).toLinearMap))
    rw [conjSubmodule_comap_baseChangeEquiv]
    exact (Submodule.orderIsoMapComap (e.baseChange ℚ ℂ V U)).symm.isCompl_iff.mp (H.opposed p)

@[simp] theorem transport_hodge_step (H : PureHodgeStructure U k) (e : V ≃ₗ[ℚ] U)
    (p : ℤ) :
    (H.transport e).hodge.step p = (H.hodge.step p).comap (e.baseChange ℚ ℂ V U).toLinearMap := rfl
end PureHodgeStructure

namespace MixedHodgeStructure
variable [FiniteDimensional ℚ V]

/-- Tate twist over rational coefficients, with actual weight and Hodge reindexing. -/
def tateTwist (H : MixedHodgeStructure V) (r : ℤ) : MixedHodgeStructure V where
  weight := H.weight.shift (2 * r)
  hodge := H.hodge.shift r
  graded_pure := by
    intro n p
    have hden : n - 1 + 2 * r = n + 2 * r - 1 := by omega
    have hindex : n - p + 1 + r = n + 2 * r - (p + r) + 1 := by omega
    have hpure := H.graded_pure (n + 2 * r) (p + r)
    change IsCompl
      (((H.hodge.step (p + r)).comap ((H.weight.step (n + 2 * r)).subtype.baseChange ℂ)).map
        (complexGradedProjection (H.weight.step (n + 2 * r)) (H.weight.step (n - 1 + 2 * r))))
      (conjSubmodule
        (((H.hodge.step (n - p + 1 + r)).comap ((H.weight.step (n + 2 * r)).subtype.baseChange ℂ)).map
          (complexGradedProjection (H.weight.step (n + 2 * r)) (H.weight.step (n - 1 + 2 * r)))))
    rw [hden, hindex]
    exact hpure

@[simp] theorem tateTwist_weight_step (H : MixedHodgeStructure V) (r n : ℤ) :
    (H.tateTwist r).weight.step n = H.weight.step (n + 2 * r) := rfl

@[simp] theorem tateTwist_hodge_step (H : MixedHodgeStructure V) (r p : ℤ) :
    (H.tateTwist r).hodge.step p = H.hodge.step (p + r) := rfl

end MixedHodgeStructure
end CodexAIGC.MixedHodge



