import CodexAIGCAnalyticInjectiveDimension
import CodexAIGCAnalyticUnivalentDerivative
import CodexAIGCAnalyticZeroSetSlice
import Mathlib.LinearAlgebra.Determinant

noncomputable section
set_option autoImplicit false

open Filter ContinuousLinearMap
open scoped Topology BigOperators

namespace CodexAIGC.ComplexAnalysis

private def jacobianDet {n : ℕ} (f : (Fin n → ℂ) → Fin n → ℂ) (p : Fin n → ℂ) : ℂ :=
  (fderiv ℂ f p).toLinearMap.det

private theorem jacobianDet_eq_zero_iff {n : ℕ}
    {f : (Fin n → ℂ) → Fin n → ℂ} {p : Fin n → ℂ} :
    jacobianDet f p = 0 ↔ ¬ Function.Injective (fderiv ℂ f p) := by
  rw [jacobianDet, LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot]
  rfl

private theorem analyticAt_jacobianDet {n : ℕ}
    {f : (Fin n → ℂ) → Fin n → ℂ} {p : Fin n → ℂ} (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (jacobianDet f) p := by
  change AnalyticAt ℂ (fun x => (fderiv ℂ f x).toLinearMap.det) p
  simp only [← LinearMap.det_toMatrix', Matrix.det_apply',
    LinearMap.toMatrix'_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro j _
  let v : Fin n → ℂ := Pi.single j 1
  let ev := ContinuousLinearMap.apply ℂ (Fin n → ℂ) v
  let pr := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) (σ j)
  have hentry := ((pr.comp ev).analyticAt (fderiv ℂ f p)).comp hf.fderiv
  exact hentry

private theorem fderiv_injective_of_locallyInjective_fin_one
    {f : (Fin 1 → ℂ) → Fin 1 → ℂ} {p : Fin 1 → ℂ} (h : LocallyInjectiveAnalytic f p) :
    Function.Injective (fderiv ℂ f p) := by
  let B := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  have hp : B.symm (B p) = p := B.symm_apply_apply p
  have h' : LocallyInjectiveAnalytic f (B.symm (B p)) := hp.symm ▸ h
  have hG := h'.changeCoordinates B.symm B
  obtain ⟨U, hU, hi⟩ := hG.injOn_nhds
  have hD := deriv_ne_zero_of_analyticAt_injOn hG.analyticAt hU hi
  have hD' : fderiv ℂ (B ∘ f ∘ B.symm) (B p) 1 ≠ 0 :=
    hG.analyticAt.differentiableAt.hasFDerivAt.hasDerivAt.deriv ▸ hD
  rw [← hp]
  exact (fderiv_injective_changeCoordinates B.symm B h'.analyticAt).mp
    (scalarCLM_bijective_of_apply_one_ne_zero _ hD').1

/-- An analytic map of equal-dimensional complex coordinate spaces that is
injective on a neighborhood has injective differential at its center. -/
theorem fderiv_injective_of_locallyInjective_fin_square {n : ℕ}
    {f : (Fin n → ℂ) → Fin n → ℂ} {p : Fin n → ℂ} (h : LocallyInjectiveAnalytic f p) :
    Function.Injective (fderiv ℂ f p) := by
  induction n with
  | zero => intro x y _; exact Subsingleton.elim x y
  | succ n ih =>
    cases n with
    | zero => exact fderiv_injective_of_locallyInjective_fin_one h
    | succ n =>
      obtain ⟨U, hU, hp, hA, hI⟩ := h.exists_open_analyticOnNhd_injOn
      have hU' : U ∈ 𝓝 p := hU.mem_nhds hp
      have hpositive : ∀ q ∈ U, fderiv ℂ f q ≠ 0 → Function.Injective (fderiv ℂ f q) := by
        intro q hq hD
        obtain ⟨g, b, hg, he⟩ := exists_locallyInjective_fin_slice_of_fderiv_ne_zero
          ⟨hA q hq, ⟨U, hU.mem_nhds hq, hI⟩⟩ hD
        exact he.mpr (ih hg)
      by_contra hi
      have hJ : AnalyticOnNhd ℂ (jacobianDet f) U :=
        fun q hq => analyticAt_jacobianDet (hA q hq)
      have hp0 := jacobianDet_eq_zero_iff.mpr hi
      have hJnon : ¬ ∀ᶠ q in 𝓝 p, jacobianDet f q = 0 := by
        intro hzero
        apply not_eventually_fderiv_eq_zero_of_analyticAt_injOn h.analyticAt hU' hI
        filter_upwards [hU', hzero] with q hq hqJ
        by_contra hqD
        exact (jacobianDet_eq_zero_iff.mp hqJ) (hpositive q hq hqD)
      obtain ⟨q, hq, _, b, a, ha, hab, V, hV, haI, hVim⟩ :=
        exists_analytic_slice_in_analytic_zero_set hU hJ hp hp0 hJnon
      have hB : AnalyticAt ℂ (f ∘ a) b := (hA (a b) (hab.symm ▸ hq)).comp ha
      have hBI : Set.InjOn (f ∘ a) V := by
        intro v hv w hw he
        exact haI hv hw (hI (hVim v hv).1 (hVim w hw).1 he)
      apply not_eventually_fderiv_eq_zero_of_analyticAt_injOn hB hV hBI
      filter_upwards [hV, ha.eventually_analyticAt] with v hv hva
      obtain ⟨hvU, hvJ⟩ := hVim v hv
      have hv0 : fderiv ℂ f (a v) = 0 := by
        by_contra hD
        exact (jacobianDet_eq_zero_iff.mp hvJ) (hpositive (a v) hvU hD)
      rw [fderiv_comp v (hA _ hvU).differentiableAt hva.differentiableAt, hv0, zero_comp]

#print axioms fderiv_injective_of_locallyInjective_fin_square

end CodexAIGC.ComplexAnalysis
