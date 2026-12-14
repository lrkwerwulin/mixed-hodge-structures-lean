import CodexAIGCManifoldPullbackChartCalculus

/-! Pullback of a smooth form is an actual smooth alternating-cotangent
section. Its regularity is derived from actual local smooth pullback. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open Bundle FiberBundle Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open LocalDifferentialForms
variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
  [IsManifold I ∞ M] [IsManifold J ∞ N]
  [I.Boundaryless] [J.Boundaryless]

def pullbackChartRepresentative {n : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : SmoothForm (M := N) J n) (x₀ : M) (y₀ : N) :
    SmoothFormOnRaw E (pullbackChartDomain I J f x₀ y₀) n :=
  rawPullbackWithin (pullbackChartDomain_isOpen I J f hf x₀ y₀).uniqueDiffOn
    (pullbackChartMap I J f x₀ y₀) (pullbackChartMap_contDiffOn I J f hf x₀ y₀)
    (pullbackChartMap_mapsTo I J f x₀ y₀) n (chartRawForm J α y₀)

omit [J.Boundaryless] in
theorem pullbackValues_coordinate {n : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : SmoothForm (M := N) J n) (x₀ : M) (y₀ : N) (x : M)
    (hx : x ∈ (extChartAt I x₀).source)
    (hy : f x ∈ (extChartAt J y₀).source) :
    (formTrivialization I n x₀ ⟨x,pullbackValues I J f α x⟩).2 =
      pullbackChartRepresentative I J f hf α x₀ y₀ (extChartAt I x₀ x) := by
  have hx' : x ∈ (chartAt H x₀).source := by simpa only [extChartAt_source] using hx
  have hz : extChartAt I x₀ x ∈ pullbackChartDomain I J f x₀ y₀ := by
    constructor
    · exact (extChartAt I x₀).map_source hx
    · simpa only [mem_preimage, (extChartAt I x₀).left_inv hx] using hy
  have hcoord : (formTrivialization I n x₀ ⟨x,pullbackValues I J f α x⟩).2 =
      (pullbackValues I J f α x).compContinuousLinearMap
        (mfderivWithin 𝓘(ℝ,E) I (extChartAt I x₀).symm (range I)
          (extChartAt I x₀ x)) := by
    change ContinuousAlternatingMap.inCoordinates
      (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M ℝ) E ℝ x₀ x x₀ x (pullbackValues I J f α x) = _
    unfold ContinuousAlternatingMap.inCoordinates
    rw [TangentBundle.symmL_trivializationAt hx']
    ext v
    simp [Bundle.Trivial.fiberBundle_trivializationAt',
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rfl
  rw [hcoord, pullbackValues_coordinate_square I J f α x₀ y₀ x hy,
    pullbackChartDerivative_eq_fderiv I J f hf x₀ y₀ x hx hy]
  rw [←fderivWithin_of_isOpen (pullbackChartDomain_isOpen I J f hf x₀ y₀) hz]
  unfold pullbackChartRepresentative
  rw [rawPullbackWithin_apply]
  change _ = (bundleCoefficients J α y₀
    ((extChartAt J y₀).symm (extChartAt J y₀
      (f ((extChartAt I x₀).symm (extChartAt I x₀ x)))))).compContinuousLinearMap _
  rw [(extChartAt I x₀).left_inv hx, (extChartAt J y₀).left_inv hy]

omit [J.Boundaryless] in
theorem pullbackValues_contMDiff {n : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : SmoothForm (M := N) J n) :
    ContMDiff I (I.prod 𝓘(ℝ,E [⋀^Fin n]→L[ℝ] ℝ)) ∞
      (fun x => Bundle.TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] ℝ) x
        (pullbackValues I J f α x)) := by
  intro x₀
  rw [contMDiffAt_section x₀]
  let U : Set M := (extChartAt I x₀).source ∩ f ⁻¹' (extChartAt J (f x₀)).source
  have hU : IsOpen U := (isOpen_extChartAt_source x₀).inter
    ((isOpen_extChartAt_source (f x₀)).preimage hf.continuous)
  have hx₀ : x₀ ∈ U := ⟨mem_extChartAt_source x₀,mem_extChartAt_source (f x₀)⟩
  have hc := (contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)).mono
    (show U ⊆ (chartAt H x₀).source from by
      intro x hx; simpa only [extChartAt_source] using hx.1)
  have hs := (rawForm_contDiffOn
    (pullbackChartRepresentative I J f hf α x₀ (f x₀))).contMDiffOn.comp hc
    (by
      intro x hx
      exact ⟨(extChartAt I x₀).map_source hx.1,
        by simpa only [mem_preimage,(extChartAt I x₀).left_inv hx.1] using hx.2⟩)
  have hcoords : ContMDiffOn I 𝓘(ℝ,E [⋀^Fin n]→L[ℝ] ℝ) ∞
      (fun x => (formTrivialization I n x₀ ⟨x,pullbackValues I J f α x⟩).2) U :=
    hs.congr (by intro x hx; exact pullbackValues_coordinate I J f hf α x₀ (f x₀) x hx.1 hx.2)
  exact (hcoords x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀)

def pullback {n : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : SmoothForm (M := N) J n) : SmoothForm (M := M) I n :=
  ⟨pullbackValues I J f α,pullbackValues_contMDiff I J f hf α⟩

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
