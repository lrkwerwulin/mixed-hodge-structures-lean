import CodexAIGCExtendedSimplexCubicalIntegralLinear
import CodexAIGCSmoothSingularOneIntegration
import CodexAIGCManifoldOpenInverseChartDerivative

/-! The genuine scalar-to-one-tuple map intertwines the cubical and
interval parameterizations on their actual open preimage domains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms

def oneCubeTuple : ℝ →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)

lemma cubeSimplexPolynomial_one_tuple (t : ℝ) :
    cubeSimplexPolynomial 1 (oneCubeTuple t) = oneSimplexAffinePath t := by
  have h0 : cubeSimplexPolynomial 1 (oneCubeTuple t) 0 = 1-t := by
    simp [cubeSimplexPolynomial,oneCubeTuple]
  have hsum := cubeSimplexPolynomial_sum 1 (oneCubeTuple t)
  rw [Fin.sum_univ_two,h0] at hsum
  have h1 : cubeSimplexPolynomial 1 (oneCubeTuple t) 1 = t := by linarith
  funext i
  fin_cases i
  · change cubeSimplexPolynomial 1 (oneCubeTuple t) 0 = 1-t
    exact h0
  · change cubeSimplexPolynomial 1 (oneCubeTuple t) 1 = t
    exact h1

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

def ExtendedSimplex.intervalCubeMap (s : ExtendedSimplex (M := M) I 1) :
    s.intervalDomain → s.cubeDomain :=
  fun t => ⟨oneCubeTuple t,by
    change cubeSimplexPolynomial 1 (oneCubeTuple t) ∈ s.neighborhood
    rw [cubeSimplexPolynomial_one_tuple]
    exact t.2⟩

lemma ExtendedSimplex.intervalCubeMap_contMDiff (s : ExtendedSimplex (M := M) I 1) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 1 → ℝ) ∞ s.intervalCubeMap := by
  apply (ContMDiff.subtypeVal_comp_iff s.cubeDomain _).mp
  exact oneCubeTuple.contDiff.contMDiff.comp contMDiff_subtype_val

lemma ExtendedSimplex.intervalCubeMap_extension (s : ExtendedSimplex (M := M) I 1) :
    s.cubeExtension ∘ s.intervalCubeMap = s.intervalPath := by
  funext t
  apply congrArg s.extension
  apply Subtype.ext
  exact cubeSimplexPolynomial_one_tuple t

lemma ExtendedSimplex.intervalCubeMap_mfderiv (s : ExtendedSimplex (M := M) I 1)
    (t : s.intervalDomain) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 1 → ℝ) s.intervalCubeMap t = oneCubeTuple := by
  have htarget := mfderiv_comp t
    ((contMDiff_subtype_val (I := 𝓘(ℝ,Fin 1 → ℝ)) (U := s.cubeDomain) (n := ∞)).mdifferentiableAt (by simp))
    ((s.intervalCubeMap_contMDiff).mdifferentiableAt (by simp))
  have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 1 → ℝ) ∞ oneCubeTuple :=
    oneCubeTuple.contDiff.contMDiff
  have hsource := mfderiv_comp t
    (hs.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := s.intervalDomain) (n := ∞)).mdifferentiableAt (by simp))
  have he : (Subtype.val : s.cubeDomain → (Fin 1 → ℝ)) ∘ s.intervalCubeMap =
      oneCubeTuple ∘ Subtype.val := rfl
  rw [he,hsource] at htarget
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg (fun L => L v) htarget
  simp only [mfderiv_eq_fderiv,oneCubeTuple.hasFDerivAt.fderiv] at h
  change oneCubeTuple (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (Subtype.val : s.intervalDomain → ℝ) t v) =
    mfderiv 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,Fin 1 → ℝ)
      (Subtype.val : s.cubeDomain → (Fin 1 → ℝ)) (s.intervalCubeMap t)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 1 → ℝ) s.intervalCubeMap t v) at h
  rw [openSubtype_mfderiv_apply,openSubtype_mfderiv_apply] at h
  exact h.symm

end CodexAIGC.MixedHodge.SmoothSingular
