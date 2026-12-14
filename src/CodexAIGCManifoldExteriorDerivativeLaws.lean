import CodexAIGCManifoldExteriorDerivativeSmoothSection

/-! The actual global exterior derivative is linear and squares to zero.
Both conclusions are reduced to its actual chart quotient realization
and the verified local linear exterior derivative and square-zero law. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open LocalDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

theorem chartForm_exteriorDerivative {n : ℕ} (α : SmoothForm (M := M) I n) (x₀ : M) :
    chartForm I (exteriorDerivative I α) x₀ = chartExteriorDerivative I α x₀ := by
  rw [←chartDerivativeRepresentative_class I α x₀]
  apply (class_eq_iff _ _).mpr
  intro z hz
  let x := (extChartAt I x₀).symm z
  have hx : x ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  change (formTrivialization I (n+1) x₀ ⟨x,exteriorDerivativeValues I α x⟩).2 = _
  rw [exteriorDerivativeValues_coordinate I α x₀ x hx]
  rw [(extChartAt I x₀).right_inv hz]

omit [I.Boundaryless] in
theorem formValue_reconstruct {n : ℕ} (α : SmoothForm (M := M) I n)
    (x₀ x : M) (hx : x ∈ (extChartAt I x₀).source) :
    (bundleCoefficients I α x₀ x).compContinuousLinearMap
      (mfderiv I 𝓘(ℝ,E) (extChartAt I x₀) x) = α x := by
  have hx' : x ∈ (chartAt H x₀).source := by simpa only [extChartAt_source] using hx
  rw [bundleCoefficients_eq_inverseChartDerivative I α x₀ x hx']
  have hround := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := I) (x := x₀) (y := x) hx
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def]
  apply congrArg (α x)
  funext i
  exact congrArg (fun L => L (v i)) hround

omit [I.Boundaryless] in
theorem chartForm_family_injective {n : ℕ} (α β : SmoothForm (M := M) I n)
    (h : ∀ x₀, chartForm I α x₀ = chartForm I β x₀) : α = β := by
  apply smoothForm_ext
  intro x
  have hx := mem_extChartAt_source (I := I) x
  have he := congrArg
    (LocalDifferentialForms.evaluation n (extChartAt I x x)
      ((extChartAt I x).map_source hx)) (h x)
  change bundleCoefficients I α x ((extChartAt I x).symm (extChartAt I x x)) =
    bundleCoefficients I β x ((extChartAt I x).symm (extChartAt I x x)) at he
  rw [(extChartAt I x).left_inv hx] at he
  rw [←formValue_reconstruct I α x x hx,←formValue_reconstruct I β x x hx,he]

omit [I.Boundaryless] in
theorem chartForm_add {n : ℕ} (α β : SmoothForm (M := M) I n) (x₀ : M) :
    chartForm I (α+β) x₀ = chartForm I α x₀ + chartForm I β x₀ := by
  change (Submodule.Quotient.mk (chartRawForm I (α+β) x₀) : FormOn E _ n) =
    Submodule.Quotient.mk (chartRawForm I α x₀) + Submodule.Quotient.mk (chartRawForm I β x₀)
  rw [←Submodule.Quotient.mk_add]
  apply (class_eq_iff _ _).mpr
  intro z hz
  let x := (extChartAt I x₀).symm z
  have hx : x ∈ (chartAt H x₀).source := by
    simpa only [extChartAt_source] using (extChartAt I x₀).map_target hz
  change bundleCoefficients I (α+β) x₀ x = bundleCoefficients I α x₀ x + bundleCoefficients I β x₀ x
  rw [bundleCoefficients_eq_inverseChartDerivative I (α+β) x₀ x hx,
    bundleCoefficients_eq_inverseChartDerivative I α x₀ x hx,
    bundleCoefficients_eq_inverseChartDerivative I β x₀ x hx]
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM _).map_add _ _

omit [I.Boundaryless] in
theorem chartForm_smul {n : ℕ} (c : ℝ) (α : SmoothForm (M := M) I n) (x₀ : M) :
    chartForm I (c • α) x₀ = c • chartForm I α x₀ := by
  change (Submodule.Quotient.mk (chartRawForm I (c • α) x₀) : FormOn E _ n) =
    c • Submodule.Quotient.mk (chartRawForm I α x₀)
  rw [←Submodule.Quotient.mk_smul]
  apply (class_eq_iff _ _).mpr
  intro z hz
  let x := (extChartAt I x₀).symm z
  have hx : x ∈ (chartAt H x₀).source := by
    simpa only [extChartAt_source] using (extChartAt I x₀).map_target hz
  change bundleCoefficients I (c • α) x₀ x = c • bundleCoefficients I α x₀ x
  rw [bundleCoefficients_eq_inverseChartDerivative I (c • α) x₀ x hx,
    bundleCoefficients_eq_inverseChartDerivative I α x₀ x hx]
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM _).map_smul c _

omit [I.Boundaryless] in
theorem chartForm_zero (n : ℕ) (x₀ : M) :
    chartForm I (0 : SmoothForm (M := M) I n) x₀ = 0 := by
  apply (class_eq_zero_iff _).mpr
  intro z hz
  let x := (extChartAt I x₀).symm z
  have hx : x ∈ (chartAt H x₀).source := by
    simpa only [extChartAt_source] using (extChartAt I x₀).map_target hz
  change bundleCoefficients I (0 : SmoothForm (M := M) I n) x₀ x = 0
  rw [bundleCoefficients_eq_inverseChartDerivative I (0 : SmoothForm (M := M) I n) x₀ x hx]
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM _).map_zero

def exteriorDerivativeLinear (n : ℕ) :
    SmoothForm (M := M) I n →ₗ[ℝ] SmoothForm (M := M) I (n+1) where
  toFun := exteriorDerivative I
  map_add' α β := by
    apply chartForm_family_injective I
    intro x₀
    rw [chartForm_add,chartForm_exteriorDerivative,chartForm_exteriorDerivative,
      chartForm_exteriorDerivative]
    unfold chartExteriorDerivative
    rw [chartForm_add,map_add]
  map_smul' c α := by
    apply chartForm_family_injective I
    intro x₀
    rw [chartForm_smul,chartForm_exteriorDerivative,chartForm_exteriorDerivative]
    unfold chartExteriorDerivative
    rw [chartForm_smul,map_smul]
    rfl

theorem exteriorDerivative_squared {n : ℕ} (α : SmoothForm (M := M) I n) :
    exteriorDerivative I (exteriorDerivative I α) = 0 := by
  apply chartForm_family_injective I
  intro x₀
  rw [chartForm_zero,chartForm_exteriorDerivative]
  unfold chartExteriorDerivative
  rw [chartForm_exteriorDerivative]
  exact LinearMap.congr_fun
    (exteriorDerivativeOn_comp (isOpen_extChartAt_target x₀) n) (chartForm I α x₀)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
