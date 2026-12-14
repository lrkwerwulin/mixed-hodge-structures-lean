import CodexAIGCAnalyticFacePrimitive

noncomputable section
set_option autoImplicit false
open scoped Topology
open Filter

namespace CodexAIGC.LogarithmicTangentialPrimitive

open AlternatingCoordinateExpansion AnalyticCoordinateFaceRestriction AnalyticFacePrimitive

variable {d p : ℕ}

/-- A closed positive-degree tangential coefficient has a local primitive
with analytic extension. Its derivative has the same coefficient on the
normal face. The face is empty near the center in the nonvanishing case. -/
theorem exists_correction (K : Finset (Fin d)) {x : E d} {a : E d → Form d (p+1)}
    (ha : AnalyticAt ℂ a x)
    (hc : ∀ᶠ z in 𝓝 x, (∀ i ∈ K, z i = 0) →
      (extDeriv a z).compContinuousLinearMap (project K) = 0) :
    ∃ b : E d → Form d p, AnalyticAt ℂ b x ∧
      AnalyticAt ℂ (fun z => a z - extDeriv b z) x ∧
      ∀ᶠ z in 𝓝 x, (∀ i ∈ K, z i = 0) →
        (a z - extDeriv b z).compContinuousLinearMap (project K) = 0 := by
  by_cases hx : ∀ i ∈ K, x i = 0
  · obtain ⟨b,hb,_,hD⟩ := exists_tangent_primitive K hx ha hc
    have hDa : AnalyticAt ℂ (extDeriv b) x := by
      change AnalyticAt ℂ (fun z => (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (E d) ℂ)
        (fderiv ℂ b z)) x
      exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (E d) ℂ).analyticAt _).comp hb.fderiv
    refine ⟨b,hb,ha.sub hDa,?_⟩
    filter_upwards [hD] with z hz hface
    let P := project K
    have hp : P z = z := project_eq_self hface
    rw [hz]
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.sub_apply, pullback, Function.comp_def]
    change a z (fun i => P (v i)) - a (P z) (fun i => P (P (v i))) = 0
    have hid (w : E d) : P (P w) = P w := by
      have h := project_union K K w
      rw [Finset.union_self] at h
      exact h.symm
    rw [hp]
    simp only [hid, sub_self]
  · obtain ⟨i,hi,hne⟩ : ∃ i ∈ K, x i ≠ 0 := by
      by_contra! h
      exact hx h
    let b : E d → Form d p := fun _ => 0
    have hb : AnalyticAt ℂ b x := analyticAt_const
    have hDb : extDeriv b = 0 := by
      funext z
      have hd : fderiv ℂ b z = 0 := (hasFDerivAt_const (𝕜 := ℂ) (0 : Form d p) z).fderiv
      rw [extDeriv, hd]
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (E d) ℂ).map_zero
    refine ⟨b,hb,by simpa only [hDb, Pi.zero_apply, sub_zero] using ha,?_⟩
    have h := (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).continuous.continuousAt.eventually_ne hne
    filter_upwards [h] with z hz hface
    exact (hz (hface i hi)).elim

#print axioms exists_correction

end CodexAIGC.LogarithmicTangentialPrimitive
