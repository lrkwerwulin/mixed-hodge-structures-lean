import CodexAIGCSmoothSingularMapCochains
import CodexAIGCSmoothSingularIntegrationLowDegrees
import CodexAIGCManifoldDeRhamPullback

/-! Actual point and interval integration commute with smooth manifold
pullback. Representative independence connects neighborhood composition
to the genuine native smooth singular maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms NativeSingularCochains
variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)

lemma smoothSingularVertex_map (f : M → N) (hf : ContMDiff I J ∞ f)
    (n : ℕ) (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (i : Fin (n+1)) :
    smoothSingularVertex ((smoothSingularMap I J f hf).app _ σ) i =
      f (smoothSingularVertex σ i) := by
  rfl

variable [IsManifold I ∞ M] [IsManifold J ∞ N] [I.Boundaryless] [J.Boundaryless]

omit [J.Boundaryless] in
lemma ExtendedSimplex.oneIntegral_postcompose (s : ExtendedSimplex (M := M) I 1)
    (f : M → N) (hf : ContMDiff I J ∞ f) (α : SmoothForm (M := N) J 1) :
    (s.postcompose I J f hf).oneIntegral α = s.oneIntegral (pullback I J f hf α) := by
  change openIntervalFormIntegral s.intervalDomain
      (pullback 𝓘(ℝ, ℝ) J (f ∘ s.intervalPath)
        (hf.comp s.intervalPath_contMDiff) α) =
    openIntervalFormIntegral s.intervalDomain
      (pullback 𝓘(ℝ, ℝ) I s.intervalPath s.intervalPath_contMDiff
        (pullback I J f hf α))
  rw [pullback_comp 𝓘(ℝ, ℝ) I J s.intervalPath s.intervalPath_contMDiff f hf α]

omit [J.Boundaryless] in
lemma smoothSingularOneIntegral_map (f : M → N) (hf : ContMDiff I J ∞ f)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 1)))
    (α : SmoothForm (M := N) J 1) :
    smoothSingularOneIntegral ((smoothSingularMap I J f hf).app _ σ) α =
      smoothSingularOneIntegral σ (pullback I J f hf α) := by
  let s := chosenOneSimplexExtension σ
  have hs : (s.postcompose I J f hf).singularSimplex J =
      ((smoothSingularMap I J f hf).app _ σ).1 := by
    rw [s.postcompose_singularSimplex,chosenOneSimplexExtension_spec]
    rfl
  rw [smoothSingularOneIntegral_extension (I := J)
    ((smoothSingularMap I J f hf).app _ σ) (s.postcompose I J f hf) hs α]
  rw [s.oneIntegral_postcompose I J f hf α]
  exact (smoothSingularOneIntegral_extension σ s
    (chosenOneSimplexExtension_spec σ) (pullback I J f hf α)).symm

omit [J.Boundaryless] in
lemma smoothSingularZeroIntegral_map (f : M → N) (hf : ContMDiff I J ∞ f)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 0)))
    (α : SmoothForm (M := N) J 0) :
    smoothSingularZeroIntegral ((smoothSingularMap I J f hf).app _ σ) α =
      smoothSingularZeroIntegral σ (pullback I J f hf α) := by
  unfold smoothSingularZeroIntegral
  rw [smoothSingularVertex_map]
  change α (f (smoothSingularVertex σ 0)) _ =
    α (f (smoothSingularVertex σ 0)) _
  exact congrArg (α (f (smoothSingularVertex σ 0))) (Subsingleton.elim _ _)

lemma zeroIntegrationCochain_naturality (f : M → N) (hf : ContMDiff I J ∞ f) :
    zeroIntegrationCochain J ≫ (smoothSingularCochainPullback I J f hf).f 0 =
      (manifoldDeRhamPullback I J f hf).f 0 ≫ zeroIntegrationCochain I := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  change SmoothForm (M := N) J 0 at α
  apply simplicialCochain_ext (smoothSingularSet I) 0
  intro σ
  change (((smoothSingularChainMap I J f hf).f 0).hom.dualMap
      (zeroIntegrationLinear J α)) (simplexGenerator (smoothSingularSet I) 0 σ) =
    (zeroIntegrationLinear I (pullback I J f hf α))
      (simplexGenerator (smoothSingularSet I) 0 σ)
  rw [smoothSingularCochainPullback_generator]
  change (zeroIntegrationLinear J α) (simplexGenerator (smoothSingularSet J) 0
      ((smoothSingularMap I J f hf).app _ σ)) =
    (zeroIntegrationLinear I (pullback I J f hf α))
      (simplexGenerator (smoothSingularSet I) 0 σ)
  rw [zeroIntegrationCochain_generator J α ((smoothSingularMap I J f hf).app _ σ),
    zeroIntegrationCochain_generator I (pullback I J f hf α) σ]
  exact smoothSingularZeroIntegral_map I J f hf σ α

lemma oneIntegrationCochain_naturality (f : M → N) (hf : ContMDiff I J ∞ f) :
    oneIntegrationCochain J ≫ (smoothSingularCochainPullback I J f hf).f 1 =
      (manifoldDeRhamPullback I J f hf).f 1 ≫ oneIntegrationCochain I := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  change SmoothForm (M := N) J 1 at α
  apply simplicialCochain_ext (smoothSingularSet I) 1
  intro σ
  change (((smoothSingularChainMap I J f hf).f 1).hom.dualMap
      (oneIntegrationLinear J α)) (simplexGenerator (smoothSingularSet I) 1 σ) =
    (oneIntegrationLinear I (pullback I J f hf α))
      (simplexGenerator (smoothSingularSet I) 1 σ)
  rw [smoothSingularCochainPullback_generator]
  change (oneIntegrationLinear J α) (simplexGenerator (smoothSingularSet J) 1
      ((smoothSingularMap I J f hf).app _ σ)) =
    (oneIntegrationLinear I (pullback I J f hf α))
      (simplexGenerator (smoothSingularSet I) 1 σ)
  rw [oneIntegrationCochain_generator J α ((smoothSingularMap I J f hf).app _ σ),
    oneIntegrationCochain_generator I (pullback I J f hf α) σ]
  exact smoothSingularOneIntegral_map I J f hf σ α

end CodexAIGC.MixedHodge.SmoothSingular
