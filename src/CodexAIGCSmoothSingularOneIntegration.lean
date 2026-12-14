import CodexAIGCOpenIntervalFormIntegration
import CodexAIGCSmoothSingularZeroIntegration

/-! An actual smooth neighborhood extension of a one-simplex defines a
path on the open affine-line preimage of its neighborhood. This contains
the whole unit interval and requires no global extension of the path. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

def oneSimplexAffinePath (t : ℝ) : Fin 2 → ℝ := ![1-t,t]

theorem oneSimplexAffinePath_contDiff : ContDiff ℝ ∞ oneSimplexAffinePath := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [oneSimplexAffinePath]
  exact contDiff_const.sub contDiff_id
  exact contDiff_id

def ExtendedSimplex.intervalDomain (s : ExtendedSimplex (M := M) I 1) : Opens ℝ :=
  ⟨oneSimplexAffinePath ⁻¹' s.neighborhood,
    s.neighborhood.isOpen.preimage oneSimplexAffinePath_contDiff.continuous⟩

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem ExtendedSimplex.intervalDomain_contains (s : ExtendedSimplex (M := M) I 1) :
    Icc (0 : ℝ) 1 ⊆ s.intervalDomain := by
  intro t ht
  exact s.contains ((stdSimplexEquivIcc ℝ).symm ⟨t,ht⟩)

def ExtendedSimplex.intervalEmbedding (s : ExtendedSimplex (M := M) I 1) :
    s.intervalDomain → s.neighborhood := fun t => ⟨oneSimplexAffinePath t,t.2⟩

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem ExtendedSimplex.intervalEmbedding_contMDiff (s : ExtendedSimplex (M := M) I 1) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ s.intervalEmbedding := by
  apply (ContMDiff.subtypeVal_comp_iff s.neighborhood _).mp
  exact oneSimplexAffinePath_contDiff.contMDiff.comp contMDiff_subtype_val

def ExtendedSimplex.intervalPath (s : ExtendedSimplex (M := M) I 1) :
    s.intervalDomain → M := s.extension ∘ s.intervalEmbedding

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem ExtendedSimplex.intervalPath_contMDiff (s : ExtendedSimplex (M := M) I 1) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ s.intervalPath :=
  s.smooth.comp s.intervalEmbedding_contMDiff

def ExtendedSimplex.oneIntegral (s : ExtendedSimplex (M := M) I 1)
    (α : SmoothForm (M := M) I 1) : ℝ :=
  openIntervalFormIntegral s.intervalDomain
    (pullback 𝓘(ℝ, ℝ) I s.intervalPath s.intervalPath_contMDiff α)

theorem ExtendedSimplex.oneIntegral_exact (s : ExtendedSimplex (M := M) I 1)
    (α : SmoothForm (M := M) I 0) :
    s.oneIntegral (exteriorDerivative I α) =
      manifoldZeroFormValue I α (s.continuousSimplex I (stdSimplex.vertex (S := ℝ) 1)) -
      manifoldZeroFormValue I α (s.continuousSimplex I (stdSimplex.vertex (S := ℝ) 0)) := by
  have h := openIntervalFormIntegral_exact s.intervalDomain s.intervalDomain_contains
    (pullback 𝓘(ℝ, ℝ) I s.intervalPath s.intervalPath_contMDiff α)
  rw [exteriorDerivative_pullback] at h
  have hv (t : ℝ) (ht : t ∈ s.intervalDomain) :
      openIntervalZeroValue s.intervalDomain
        (pullback 𝓘(ℝ, ℝ) I s.intervalPath s.intervalPath_contMDiff α) t =
      manifoldZeroFormValue I α (s.intervalPath ⟨t,ht⟩) := by
    simp only [openIntervalZeroValue, LocalDifferentialForms.rawZeroFormScalar,
      modelNativeFormToRaw, modelNativeFormExtension, dif_pos ht]
    change α (s.intervalPath ⟨t,ht⟩) _ = α (s.intervalPath ⟨t,ht⟩) _
    apply congrArg (α (s.intervalPath ⟨t,ht⟩))
    exact Subsingleton.elim _ _
  rw [hv 1 (s.intervalDomain_contains (by constructor <;> norm_num)),
    hv 0 (s.intervalDomain_contains (by constructor <;> norm_num))] at h
  have hzero : oneSimplexAffinePath 0 =
      (stdSimplex.vertex (S := ℝ) (0 : Fin 2) : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> simp [oneSimplexAffinePath, stdSimplex.vertex]
  have hone : oneSimplexAffinePath 1 =
      (stdSimplex.vertex (S := ℝ) (1 : Fin 2) : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> simp [oneSimplexAffinePath, stdSimplex.vertex]
  simpa [ExtendedSimplex.oneIntegral, ExtendedSimplex.intervalPath,
    ExtendedSimplex.intervalEmbedding, ExtendedSimplex.continuousSimplex,
    hzero, hone] using h

end CodexAIGC.MixedHodge.SmoothSingular
