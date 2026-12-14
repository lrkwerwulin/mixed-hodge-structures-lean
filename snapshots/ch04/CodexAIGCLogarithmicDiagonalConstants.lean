import CodexAIGCAnalyticFaceZeroConstant
import CodexAIGCLogarithmicClosedNormalSum
import CodexAIGCLogarithmicCorrectionCalculus

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology

namespace CodexAIGC.LogarithmicDiagonalConstants

open AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
  AnalyticCoordinateFaceRestriction LogarithmicCoordinateWeight LogarithmicFactorDerivative

variable {d m : ℕ} {ι : Type} [Fintype ι]

/-- A face contributes at the center precisely when it passes through it. -/
def active (N : ι → Fin (m+1) → Fin d) (x : E d) (i : ι) : Prop :=
  ∀ j ∈ coordinateSet (N i), x j = 0

/-- Keep the actual value on active faces and discard the empty face germs. -/
def coefficient (N : ι → Fin (m+1) → Fin d) (x : E d)
    (a : ι → E d → Form d 0) (i : ι) : Form d 0 := by
  classical
  exact if active N x i then a i x else 0

private theorem zero_form_comp (a : Form d 0) (P : E d →L[ℂ] E d) :
    a.compContinuousLinearMap P = a := by
  apply ContinuousAlternatingMap.ext
  intro v
  change a (fun i : Fin 0 => P (v i)) = a v
  exact congrArg a (Subsingleton.elim _ _)

/-- The closedness condition on the actual normal sum makes its diagonal
coefficients equal to their values at the center, modulo lower weight.
Every face is included; faces missing the center contribute zero. -/
theorem reduction (N : ι → Fin (m+1) → Fin d)
    (hN : ∀ i, Function.Injective (N i))
    (hdist : Function.Injective fun i => coordinateSet (N i))
    (a : ι → E d → Form d 0) (B : Finset (Fin d))
    (hB : ∀ i, coordinateSet (N i) ⊆ B) {x : E d}
    (ha : ∀ i, AnalyticAt ℂ (a i) x)
    (hlow : ∀ v : Fin ((0+(m+1))+1) → E d,
      Expansion B m x (fun z => extDeriv (LogarithmicNormalExpansion.sum N a) z v))
    (J : Fin (0+(m+1)) → Fin d) (hJ : Function.Injective J) :
    Expansion (B ∩ coordinateSet J) m x
      (fun z => LogarithmicNormalExpansion.sum N
        (fun i z => a i z - coefficient N x a i) z (coordinateTuple J)) := by
  classical
  apply LogarithmicNormalExpansion.lower_at_tuple N hN hdist
    (fun i z => a i z - coefficient N x a i) B hB
    (fun i => (ha i).sub analyticAt_const) _ J hJ
  intro i
  by_cases hi : active N x i
  · have hc := LogarithmicClosedNormalSum.closed_on_faces N hN hdist a B hB ha hlow i
    have hv := AnalyticFaceZeroConstant.locally_constant (coordinateSet (N i)) hi (ha i) hc
    filter_upwards [hv] with z hz hface
    rw [coefficient, if_pos hi, hz hface, sub_self, zero_form_comp]
  · obtain ⟨j, hj⟩ := not_forall.mp hi
    obtain ⟨hj, hne⟩ := Classical.not_imp.mp hj
    have hz : ∀ᶠ z in 𝓝 x, z j ≠ 0 :=
      (continuous_apply j).continuousAt.eventually_ne hne
    filter_upwards [hz] with z hz hface
    exact False.elim (hz (hface j hj))

/-- A lower-weight constant normal sum has zero coefficient on every
face through the center. This tests the actual normal sum. -/
theorem coefficient_zero (N : ι → Fin (m+1) → Fin d)
    (hN : ∀ i, Function.Injective (N i))
    (hdist : Function.Injective fun i => coordinateSet (N i))
    (k : ι → Form d 0) (B : Finset (Fin d))
    (hB : ∀ i, coordinateSet (N i) ⊆ B) {x : E d}
    (hlow : ∀ v : Fin (0+(m+1)) → E d,
      Expansion B m x (fun z => LogarithmicNormalExpansion.sum N (fun i _ => k i) z v))
    (i : ι) (hi : active N x i) : k i = 0 := by
  have h := LogarithmicNormalExpansion.tangential_zero_of_lower N hN hdist
    (fun i _ => k i) B hB (fun _ => analyticAt_const) hlow i
  simpa only [zero_form_comp] using h.self_of_nhds hi

/-- The constant coefficients supported on active faces are determined
by the actual normal sum modulo lower weight. -/
theorem eq_of_difference_lower (N : ι → Fin (m+1) → Fin d)
    (hN : ∀ i, Function.Injective (N i))
    (hdist : Function.Injective fun i => coordinateSet (N i))
    (k l : ι → Form d 0) (B : Finset (Fin d))
    (hB : ∀ i, coordinateSet (N i) ⊆ B) {x : E d}
    (hk : ∀ i, ¬ active N x i → k i = 0)
    (hl : ∀ i, ¬ active N x i → l i = 0)
    (hdiff : ∀ v : Fin (0+(m+1)) → E d,
      Expansion B m x (fun z =>
        LogarithmicNormalExpansion.sum N (fun i _ => k i) z v -
          LogarithmicNormalExpansion.sum N (fun i _ => l i) z v)) :
    k = l := by
  funext i
  by_cases hi : active N x i
  · apply sub_eq_zero.mp
    apply coefficient_zero N hN hdist (fun i => k i - l i) B hB _ i hi
    intro v
    simpa only [LogarithmicCorrectionCalculus.normal_sub,
      ContinuousAlternatingMap.sub_apply] using hdiff v
  · rw [hk i hi, hl i hi]

end CodexAIGC.LogarithmicDiagonalConstants

#print axioms CodexAIGC.LogarithmicDiagonalConstants.reduction
#print axioms CodexAIGC.LogarithmicDiagonalConstants.coefficient_zero
#print axioms CodexAIGC.LogarithmicDiagonalConstants.eq_of_difference_lower
