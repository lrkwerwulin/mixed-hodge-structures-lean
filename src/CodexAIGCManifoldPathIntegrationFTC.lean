import CodexAIGCManifoldPathIntegration
import CodexAIGCModelOpenFormCoordinates
import CodexAIGCManifoldCoefficientChartDictionary

/-! The fundamental theorem for exact one forms along a global smooth
real path, reduced to the actual model-space exterior derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms

def realModelFormValues {n : ℕ} (α : SmoothForm (M := ℝ) 𝓘(ℝ, ℝ) n) :
    ℝ → ℝ [⋀^Fin n]→L[ℝ] ℝ := by
  exact fun t => α t

theorem realModelFormValues_contDiff {n : ℕ}
    (α : SmoothForm (M := ℝ) 𝓘(ℝ, ℝ) n) :
    ContDiff ℝ ∞ (realModelFormValues α) := by
  apply contMDiff_iff_contDiff.mp
  intro t
  have h := ((contMDiffAt_continuousAlternatingMap_bundle _).mp
    (α.contMDiff t)).2
  simp only [modelAlternatingCoordinates] at h
  convert h using 1 <;> rfl

theorem realModelChartCoefficients {n : ℕ}
    (α : SmoothForm (M := ℝ) 𝓘(ℝ, ℝ) n) (a : ℝ) :
    chartCoefficients 𝓘(ℝ, ℝ) α a = fun t => α t := by
  funext t
  simp only [chartCoefficients, Function.comp_def, bundleCoefficients_inCoordinates,
    modelAlternatingCoordinates]
  simp [extChartAt]

theorem realModelZeroForm_hasDerivAt
    (α : SmoothForm (M := ℝ) 𝓘(ℝ, ℝ) 0) (t : ℝ) :
    HasDerivAt (manifoldZeroFormValue 𝓘(ℝ, ℝ) α)
      (exteriorDerivative 𝓘(ℝ, ℝ) α t (fun _ => (1 : ℝ))) t := by
  let f := manifoldZeroFormValue 𝓘(ℝ, ℝ) α
  have hf : ContDiff ℝ ∞ f := (manifoldZeroFormValue_contMDiff 𝓘(ℝ, ℝ) α).contDiff
  have h := realChartCoefficients_exteriorDerivative 𝓘(ℝ, ℝ) α t t
    (by rw [extChartAt_model_space_eq_id]; trivial)
  rw [extChartAt_model_space_eq_id] at h
  simp only [PartialEquiv.refl_target, extDerivWithin_univ] at h
  rw [realModelChartCoefficients, realModelChartCoefficients] at h
  have he : (fun x => (α x : ℝ [⋀^Fin 0]→L[ℝ] ℝ)) =
      fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (f x) := by
    funext x
    apply DFunLike.ext
    intro v
    change α x v = α x (fun i : Fin 0 => Fin.elim0 i)
    congr 1
    funext i
    exact Fin.elim0 i
  rw [he] at h
  rw [extDeriv_constOfIsEmpty] at h
  have hd := ((hf.differentiable (by simp)) t).hasFDerivAt.hasDerivAt
  have heval : exteriorDerivative 𝓘(ℝ, ℝ) α t (fun _ => (1 : ℝ)) =
      fderiv ℝ f t 1 := by
    have hh := congrArg (fun A : ℝ [⋀^Fin 1]→L[ℝ] ℝ => A (fun _ => (1 : ℝ))) h
    convert hh using 1 <;> rfl
  rw [heval]
  exact hd

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

omit [I.Boundaryless] in
theorem pathOneFormCoefficient_continuous (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (α : SmoothForm (M := M) I 1) :
    Continuous (pathOneFormCoefficient I γ hγ α) := by
  exact ((ContinuousAlternatingMap.apply ℝ ℝ ℝ (fun _ : Fin 1 => (1 : ℝ))).continuous.comp
    (realModelFormValues_contDiff (pullback 𝓘(ℝ, ℝ) I γ hγ α)).continuous)

def oneFormLineIntegralLinear (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) : SmoothForm (M := M) I 1 →ₗ[ℝ] ℝ where
  toFun := oneFormLineIntegral I γ hγ
  map_add' α β := by
    have hα := (pathOneFormCoefficient_continuous I γ hγ α).intervalIntegrable
      (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
    have hβ := (pathOneFormCoefficient_continuous I γ hγ β).intervalIntegrable
      (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
    change (∫ t in (0 : ℝ)..1, pathOneFormCoefficient I γ hγ α t +
      pathOneFormCoefficient I γ hγ β t) = _
    exact intervalIntegral.integral_add hα hβ
  map_smul' c α := by
    have he : pathOneFormCoefficient I γ hγ (c • α) =
        fun t => c • pathOneFormCoefficient I γ hγ α t := by
      funext t
      change pullbackValues 𝓘(ℝ, ℝ) I γ (c • α) t (fun _ => (1 : ℝ)) = _
      rw [pullbackValues_smul]
      rfl
    change (∫ t in (0 : ℝ)..1, pathOneFormCoefficient I γ hγ (c • α) t) = _
    rw [he]
    exact intervalIntegral.integral_smul c _

theorem oneFormLineIntegral_exact (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (α : SmoothForm (M := M) I 0) :
    oneFormLineIntegral I γ hγ (exteriorDerivative I α) =
      manifoldZeroFormValue I α (γ 1) - manifoldZeroFormValue I α (γ 0) := by
  let β := pullback 𝓘(ℝ, ℝ) I γ hγ α
  have hd : ∀ t : ℝ, HasDerivAt (manifoldZeroFormValue 𝓘(ℝ, ℝ) β)
      (pathOneFormCoefficient I γ hγ (exteriorDerivative I α) t) t := by
    intro t
    have h := realModelZeroForm_hasDerivAt β t
    rw [path_pullback_exteriorDerivative I γ hγ α] at h
    exact h
  have hi := (pathOneFormCoefficient_continuous I γ hγ (exteriorDerivative I α)).intervalIntegrable
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  have hv (t : ℝ) : manifoldZeroFormValue 𝓘(ℝ, ℝ) β t =
      manifoldZeroFormValue I α (γ t) := by
    change α (γ t) (fun i : Fin 0 => mfderiv 𝓘(ℝ, ℝ) I γ t (Fin.elim0 i)) = _
    change α (γ t) _ = α (γ t) _
    apply congrArg (α (γ t))
    exact Subsingleton.elim _ _
  simpa only [oneFormLineIntegral, hv] using h

end CodexAIGC.MixedHodge.ManifoldDifferentialForms

