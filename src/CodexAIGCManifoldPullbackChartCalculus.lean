import CodexAIGCManifoldPullbackChartDomain

/-! Actual coordinate maps and their derivatives for manifold pullback. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
  [IsManifold I ∞ M] [IsManifold J ∞ N]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem pullbackChartDomain_isOpen [I.Boundaryless]
    (f : M → N) (hf : ContMDiff I J ∞ f) (x₀ : M) (y₀ : N) :
    IsOpen (pullbackChartDomain I J f x₀ y₀) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀)
    ((isOpen_extChartAt_source y₀).preimage hf.continuous)

theorem pullbackChartMap_contDiffOn (f : M → N)
    (hf : ContMDiff I J ∞ f) (x₀ : M) (y₀ : N) :
    ContDiffOn ℝ ∞ (pullbackChartMap I J f x₀ y₀)
      (pullbackChartDomain I J f x₀ y₀) := by
  have hi := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).mono
    (inter_subset_left : pullbackChartDomain I J f x₀ y₀ ⊆ _)
  have hfU : ContMDiffOn I J ∞ f Set.univ := hf.contMDiffOn
  have hfi := hfU.comp hi (by intro z hz; exact mem_univ _)
  have h := (contMDiffOn_extChartAt (I := J) (x := y₀) (n := ∞)).comp hfi
    (by intro z hz; simpa only [extChartAt_source,mem_preimage,Function.comp_apply] using hz.2)
  simpa only [pullbackChartMap,pullbackChartDomain, Function.comp_assoc] using h.contDiffOn

def pullbackChartDerivative (f : M → N) (x₀ : M) (y₀ : N) (x : M) : E →L[ℝ] F :=
  (mfderiv J 𝓘(ℝ,F) (extChartAt J y₀) (f x)).comp
    ((mfderiv I J f x).comp
      (mfderivWithin 𝓘(ℝ,E) I (extChartAt I x₀).symm (range I)
        (extChartAt I x₀ x)))

theorem pullbackChartDerivative_eq_fderiv [I.Boundaryless]
    (f : M → N) (hf : ContMDiff I J ∞ f) (x₀ : M) (y₀ : N) (x : M)
    (hx : x ∈ (extChartAt I x₀).source)
    (hy : f x ∈ (extChartAt J y₀).source) :
    pullbackChartDerivative I J f x₀ y₀ x =
      fderiv ℝ (pullbackChartMap I J f x₀ y₀) (extChartAt I x₀ x) := by
  have hz := (extChartAt I x₀).map_source hx
  have hi : MDifferentiableAt 𝓘(ℝ,E) I (extChartAt I x₀).symm
      (extChartAt I x₀ x) := by
    simpa only [I.range_eq_univ, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm (I := I) hz)
  have he := (extChartAt I x₀).left_inv hx
  have hy' : f x ∈ (chartAt G y₀).source := by
    simpa only [extChartAt_source] using hy
  have htarget := mdifferentiableAt_extChartAt (I := J) hy'
  have hfx : MDifferentiableAt I J f x := hf.mdifferentiableAt (by simp)
  have houter := mfderiv_comp x htarget hfx
  have hcomp : MDifferentiableAt I 𝓘(ℝ,F) (extChartAt J y₀ ∘ f) x :=
    htarget.comp x hfx
  have hcomp' : MDifferentiableAt I 𝓘(ℝ,F) (extChartAt J y₀ ∘ f)
      ((extChartAt I x₀).symm (extChartAt I x₀ x)) := by
    simpa only [he] using hcomp
  have hc := mfderiv_comp (extChartAt I x₀ x) hcomp' hi
  rw [he, mfderiv_eq_fderiv, houter] at hc
  unfold pullbackChartDerivative
  rw [I.range_eq_univ, mfderivWithin_univ]
  simpa only [pullbackChartMap, Function.comp_assoc, ContinuousLinearMap.comp_assoc] using hc.symm

omit [IsManifold I ∞ M] in
theorem pullbackValues_coordinate_square {n : ℕ} (f : M → N)
    (α : SmoothForm (M := N) J n) (x₀ : M) (y₀ : N) (x : M)
    (hy : f x ∈ (extChartAt J y₀).source) :
    (pullbackValues I J f α x).compContinuousLinearMap
      (mfderivWithin 𝓘(ℝ,E) I (extChartAt I x₀).symm (range I)
        (extChartAt I x₀ x)) =
    (bundleCoefficients J α y₀ (f x)).compContinuousLinearMap
      (pullbackChartDerivative I J f x₀ y₀ x) := by
  have h := formValue_reconstruct J α y₀ (f x) hy
  ext v
  simp only [pullbackValues, pullbackChartDerivative,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact (congrArg (fun A => A (fun i => mfderiv I J f x
    (mfderivWithin 𝓘(ℝ,E) I (extChartAt I x₀).symm (range I)
      (extChartAt I x₀ x) (v i)))) h).symm

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
