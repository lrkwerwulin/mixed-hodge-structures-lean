import CodexAIGCLocallyInjectiveAnalyticSlices
import CodexAIGCAnalyticNonzeroDerivativeNearby

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace CodexAIGC.ComplexAnalysis

theorem LocallyInjectiveAnalytic.exists_open_analyticOnNhd_injOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {p : E} (h : LocallyInjectiveAnalytic f p) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ AnalyticOnNhd ℂ f U ∧ Set.InjOn f U := by
  obtain ⟨V, hV, hi⟩ := h.injOn_nhds
  obtain ⟨U, hUV, hU, hp⟩ := mem_nhds_iff.mp (inter_mem hV h.analyticAt.eventually_analyticAt)
  exact ⟨U, hU, hp, fun q hq => (hUV hq).2, hi.mono (fun q hq => (hUV hq).1)⟩

/-- Local analytic injectivity forces the dimension of the source to be
at most that of the target. -/
theorem fin_le_of_locallyInjectiveAnalytic {m n : ℕ}
    {f : (Fin m → ℂ) → Fin n → ℂ} {p : Fin m → ℂ} (h : LocallyInjectiveAnalytic f p) :
    m ≤ n := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact le_rfl
    | succ m =>
      obtain ⟨U, hU, hi⟩ := h.injOn_nhds
      exfalso
      apply not_eventually_fderiv_eq_zero_of_analyticAt_injOn h.analyticAt hU hi
      exact Filter.Eventually.of_forall (fun _ => Subsingleton.elim _ _)
  | succ n ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      obtain ⟨U, hU, hp, hA, hI⟩ := h.exists_open_analyticOnNhd_injOn
      have hU' : U ∈ 𝓝 p := hU.mem_nhds hp
      have hD := not_eventually_fderiv_eq_zero_of_analyticAt_injOn h.analyticAt hU' hI
      obtain ⟨q, hq, hqD⟩ := ((Filter.not_eventually.mp hD).and_eventually hU').exists
      obtain ⟨g, b, hg, _⟩ := exists_locallyInjective_fin_slice_of_fderiv_ne_zero
        ⟨hA q hqD, ⟨U, hU.mem_nhds hqD, hI⟩⟩ hq
      exact Nat.succ_le_succ (ih hg)

#print axioms LocallyInjectiveAnalytic.exists_open_analyticOnNhd_injOn
#print axioms fin_le_of_locallyInjectiveAnalytic

end CodexAIGC.ComplexAnalysis
