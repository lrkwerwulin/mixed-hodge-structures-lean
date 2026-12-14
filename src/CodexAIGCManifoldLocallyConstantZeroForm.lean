import CodexAIGCManifoldClosedZeroLocallyConstant

/-! Locally constant functions construct genuine smooth zero-form sections;
their closedness is derived in the actual chart derivative dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem manifoldLocallyConstant_contMDiff (f : LocallyConstant M ℝ) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ f := by
  intro x
  exact contMDiffAt_const.congr_of_eventuallyEq (f.isLocallyConstant.eventually_eq x)

theorem locallyConstantZeroValues_contMDiff (f : LocallyConstant M ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ,E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
      (fun x => Bundle.TotalSpace.mk' (E [⋀^Fin 0]→L[ℝ] ℝ) x
        (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x))) := by
  intro x₀
  apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨contMDiffAt_id,?_⟩
  have h := ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toContinuousLinearEquiv.contDiff
    (n := ∞)).contDiffAt.comp_contMDiffAt (manifoldLocallyConstant_contMDiff I f x₀)
  convert h using 1 <;> first
  | rfl
  | funext x; ext v; simp [ContinuousAlternatingMap.inCoordinates,
      Bundle.Trivial.fiberBundle_trivializationAt',
      ContinuousAlternatingMap.compContinuousLinearMap_apply]

def manifoldLocallyConstantZeroForm (f : LocallyConstant M ℝ) : SmoothForm (M := M) I 0 :=
  ⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x),
    locallyConstantZeroValues_contMDiff I f⟩

theorem manifoldLocallyConstantZeroForm_value (f : LocallyConstant M ℝ) (x : M) :
    manifoldZeroFormValue I (manifoldLocallyConstantZeroForm I f) x = f x := rfl

theorem manifoldLocallyConstantZeroForm_closed [I.Boundaryless] (f : LocallyConstant M ℝ) :
    exteriorDerivative I (manifoldLocallyConstantZeroForm I f) = 0 := by
  apply chartForm_family_injective I
  intro x₀
  rw [chartForm_exteriorDerivative,chartForm_zero]
  apply (LocalDifferentialForms.class_eq_zero_iff _).mpr
  intro z hz
  have hzero := (f.isLocallyConstant.eventually_eq ((extChartAt I x₀).symm z))
  have hconst : ∀ᶠ y in 𝓝 z,
      LocalDifferentialForms.rawZeroFormScalar
        (chartRawForm I (manifoldLocallyConstantZeroForm I f) x₀) y =
      f ((extChartAt I x₀).symm z) := by
    have hc := (continuousOn_extChartAt_symm (I := I) x₀ z hz).continuousAt
      ((isOpen_extChartAt_target (I := I) x₀).mem_nhds hz)
    filter_upwards [hc.tendsto.eventually hzero,
      (isOpen_extChartAt_target (I := I) x₀).mem_nhds hz] with y hy hyt
    rw [manifoldZeroFormValue_chart I _ x₀ y hyt,manifoldLocallyConstantZeroForm_value]
    exact hy
  change extDerivWithin
    (chartRawForm I (manifoldLocallyConstantZeroForm I f) x₀ : E → E [⋀^Fin 0]→L[ℝ] ℝ)
    (extChartAt I x₀).target z = 0
  rw [LocalDifferentialForms.rawZeroForm_eq_from_scalar]
  have heq : (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
      (LocalDifferentialForms.rawZeroFormScalar
        (chartRawForm I (manifoldLocallyConstantZeroForm I f) x₀) y)) =ᶠ[𝓝 z]
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
        (f ((extChartAt I x₀).symm z))) := hconst.mono (fun _ h => congrArg _ h)
  rw [extDerivWithin,heq.fderivWithin_eq_of_nhds]
  simp
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
