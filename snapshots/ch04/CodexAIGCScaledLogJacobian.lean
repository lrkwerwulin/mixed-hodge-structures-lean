import CodexAIGCWeightedLogDerivative

noncomputable section
set_option autoImplicit false

open Filter ContinuousLinearMap
open scoped Topology BigOperators

namespace CodexAIGC.ComplexAnalysis

private abbrev Coord (d : ℕ) := Fin d → ℂ

private def coordinateInsert {d : ℕ} (i : Fin d) : ℂ →L[ℂ] Coord d :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single i 1)

private theorem fderiv_coord {d e : ℕ} {F : Coord d → Coord e} {x : Coord d}
    (h : DifferentiableAt ℂ F x) (i : Fin e) (v : Coord d) :
    fderiv ℂ (fun z => F z i) x v = fderiv ℂ F x v i := by
  have h' := ((ContinuousLinearMap.proj i : Coord e →L[ℂ] ℂ).hasFDerivAt).comp x h.hasFDerivAt
  exact congrArg (fun k : Coord d →L[ℂ] ℂ => k v) h'.fderiv

/-- The Jacobian in coordinates adapted to normal crossings extends
holomorphically across the source divisor. -/
theorem exists_analytic_scaled_log_jacobian {d e : ℕ}
    (S : Finset (Fin d)) (T : Finset (Fin e)) {p : Coord d}
    {F : Coord d → Coord e} (hF : AnalyticAt ℂ F p)
    (hn : ∀ i ∈ T, ¬ ∀ᶠ z in 𝓝 p, F z i = 0)
    (hZ : ∀ i ∈ T, ∀ᶠ z in 𝓝 p, F z i = 0 → ∃ j ∈ S, z j = 0) :
    ∃ L : Coord d → Coord d →L[ℂ] Coord e, AnalyticAt ℂ L p ∧
      ∀ᶠ z in 𝓝 p, (∀ i ∈ T, F z i ≠ 0) → ∀ (v : Coord d) (i : Fin e),
        L z v i = (if i ∈ T then (F z i)⁻¹ else 1) *
          fderiv ℂ F z (logCoordinateScaling S z v) i := by
  classical
  have hrow (i : Fin e) :
      ∃ B : Coord d → Coord d →L[ℂ] ℂ, AnalyticAt ℂ B p ∧
        ∀ᶠ z in 𝓝 p, (∀ j ∈ T, F z j ≠ 0) → ∀ v : Coord d,
          B z v = (if i ∈ T then (F z i)⁻¹ else 1) *
            fderiv ℂ F z (logCoordinateScaling S z v) i := by
    let proj : Coord e →L[ℂ] ℂ := ContinuousLinearMap.proj i
    by_cases hi : i ∈ T
    · have ha : AnalyticAt ℂ (fun z => F z i) p := (proj.analyticAt _).comp hF
      obtain ⟨B, hB, hBe⟩ := exists_analytic_scaled_log_derivative S ha (hn i hi) (hZ i hi)
      refine ⟨B, hB, ?_⟩
      filter_upwards [hBe, hF.eventually_analyticAt] with z hz hfz
      intro hne v
      rw [hz (hne i hi) v, fderiv_coord hfz.differentiableAt, if_pos hi]
    · let B (z : Coord d) := proj.comp ((fderiv ℂ F z).comp (logCoordinateScaling S z))
      have hl : AnalyticAt ℂ (fun z => (fderiv ℂ F z).comp (logCoordinateScaling S z)) p :=
        ((compL ℂ (Coord d) (Coord d) (Coord e)).analyticAt_bilinear _).comp
          (hF.fderiv.prod (logCoordinateScaling_analytic S p))
      have ha : AnalyticAt ℂ B p :=
        ((compL ℂ (Coord d) (Coord e) ℂ) proj).analyticAt _ |>.comp hl
      refine ⟨B, ha, Eventually.of_forall fun z _ v => ?_⟩
      simp only [B, comp_apply, if_neg hi, one_mul]
      rfl
  choose B hB hBe using hrow
  let L (z : Coord d) := ∑ i : Fin e, (coordinateInsert i).comp (B i z)
  have hLA : AnalyticAt ℂ L p := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact ((compL ℂ (Coord d) ℂ (Coord e) (coordinateInsert i)).analyticAt _).comp (hB i)
  refine ⟨L, hLA, ?_⟩
  have hAll := Filter.eventually_all.mpr hBe
  filter_upwards [hAll] with z hz
  intro hne v i
  have hAt : L z v i = B i z v := by
    simp only [L, ContinuousLinearMap.sum_apply, Finset.sum_apply, comp_apply]
    rw [Finset.sum_eq_single i]
    · simp [coordinateInsert]
    · intro j _ hj
      simp [coordinateInsert, Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  exact hAt.trans (hz i hne v)

#print axioms exists_analytic_scaled_log_jacobian

end CodexAIGC.ComplexAnalysis
