import CodexAIGCExtendedSimplexIntervalCubeMap
import CodexAIGCUnitCubeOneIntegral

/-! The actual cubical one-form integral agrees with the existing
open-neighborhood interval integral, including their true derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open Set MeasureTheory
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

lemma ExtendedSimplex.intervalCubeMap_pullback (s : ExtendedSimplex (M := M) I 1)
    (α : SmoothForm (M := M) I 1) :
    pullback 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 1 → ℝ) s.intervalCubeMap s.intervalCubeMap_contMDiff
        (s.cubeForm α) =
      pullback 𝓘(ℝ,ℝ) I s.intervalPath s.intervalPath_contMDiff α := by
  change pullback _ _ _ _ (pullback _ _ _ _ α) = pullback _ _ _ _ α
  rw [←pullback_comp]
  simp only [s.intervalCubeMap_extension]

lemma ExtendedSimplex.cubeCoefficient_one_interval
    (s : ExtendedSimplex (M := M) I 1) (α : SmoothForm (M := M) I 1)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    s.cubeCoefficient α (oneCubeTuple t) =
      openIntervalFormCoefficient s.intervalDomain
        (pullback 𝓘(ℝ,ℝ) I s.intervalPath s.intervalPath_contMDiff α) t := by
  have ht' : t ∈ s.intervalDomain := s.intervalDomain_contains ht
  have hx : oneCubeTuple t ∈ s.cubeDomain := (s.intervalCubeMap ⟨t,ht'⟩).2
  unfold ExtendedSimplex.cubeCoefficient openIntervalFormCoefficient
  rw [show modelNativeFormExtension s.cubeDomain 1 (s.cubeForm α) (oneCubeTuple t) =
      s.cubeForm α ⟨oneCubeTuple t,hx⟩ from modelNativeFormExtension_apply _ _ _ ⟨_,hx⟩]
  rw [show modelNativeFormExtension s.intervalDomain 1
      (pullback 𝓘(ℝ,ℝ) I s.intervalPath s.intervalPath_contMDiff α) t =
      (pullback 𝓘(ℝ,ℝ) I s.intervalPath s.intervalPath_contMDiff α) ⟨t,ht'⟩
      from modelNativeFormExtension_apply _ _ _ ⟨t,ht'⟩]
  have h := congrArg
    (fun β : SmoothForm (M := s.intervalDomain) 𝓘(ℝ,ℝ) 1 => β ⟨t,ht'⟩ (fun _ => (1 : ℝ)))
    (s.intervalCubeMap_pullback α)
  change s.cubeForm α ⟨oneCubeTuple t,hx⟩
      (fun _ : Fin 1 => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 1 → ℝ) s.intervalCubeMap ⟨t,ht'⟩ (1 : ℝ)) = _ at h
  rw [s.intervalCubeMap_mfderiv] at h
  have hf : (fun _ : Fin 1 => oneCubeTuple 1) =
      (fun i : Fin 1 => Pi.single i (1 : ℝ)) := by
    funext i j
    simp [oneCubeTuple,show j = i from Subsingleton.elim _ _]
  rw [←hf]
  exact h

lemma ExtendedSimplex.cubeIntegral_one (s : ExtendedSimplex (M := M) I 1)
    (α : SmoothForm (M := M) I 1) : s.cubeIntegral α = s.oneIntegral α := by
  rw [ExtendedSimplex.cubeIntegral,unitCubeBox_one_integral]
  change (∫ t in (0 : ℝ)..1, s.cubeCoefficient α (oneCubeTuple t)) = _
  unfold ExtendedSimplex.oneIntegral openIntervalFormIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  exact s.cubeCoefficient_one_interval α t
    (by simpa only [uIcc_of_le zero_le_one] using ht)

end CodexAIGC.MixedHodge.SmoothSingular
