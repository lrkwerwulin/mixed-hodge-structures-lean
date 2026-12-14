import CodexAIGCSmoothSingularIntegrationCochainMap
import CodexAIGCSmoothSingularMapCochains
import CodexAIGCManifoldDeRhamPullback

/-! Genuine all-degree integration commutes with smooth manifold
pullback, first on actual neighborhood representatives and then on
native smooth singular cochains. -/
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
  [IsManifold I ∞ M] [IsManifold J ∞ N] [I.Boundaryless] [J.Boundaryless]

omit [J.Boundaryless] in
lemma ExtendedSimplex.cubeIntegral_postcompose {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : SmoothForm (M := N) J n) :
    (s.postcompose I J f hf).cubeIntegral α = s.cubeIntegral (pullback I J f hf α) := by
  change (∫ x in (unitCubeBox n : Set (Fin n → ℝ)),
    modelNativeFormExtension s.cubeDomain n
      (pullback 𝓘(ℝ,Fin n → ℝ) J (f ∘ s.cubeExtension)
        (hf.comp s.cubeExtension_contMDiff) α) x
      (fun i : Fin n => Pi.single i 1)) =
    (∫ x in (unitCubeBox n : Set (Fin n → ℝ)),
      modelNativeFormExtension s.cubeDomain n
        (pullback 𝓘(ℝ,Fin n → ℝ) I s.cubeExtension s.cubeExtension_contMDiff
          (pullback I J f hf α)) x (fun i : Fin n => Pi.single i 1))
  rw [pullback_comp 𝓘(ℝ,Fin n → ℝ) I J s.cubeExtension s.cubeExtension_contMDiff f hf α]

omit [J.Boundaryless] in
lemma smoothSingularCubeIntegral_map {n : ℕ}
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (α : SmoothForm (M := N) J n) :
    smoothSingularCubeIntegral ((smoothSingularMap I J f hf).app _ σ) α =
      smoothSingularCubeIntegral σ (pullback I J f hf α) := by
  let s := chosenSimplexExtension σ
  have hs : (s.postcompose I J f hf).singularSimplex J =
      ((smoothSingularMap I J f hf).app _ σ).1 := by
    rw [s.postcompose_singularSimplex,chosenSimplexExtension_spec]
    rfl
  rw [smoothSingularCubeIntegral_extension
    ((smoothSingularMap I J f hf).app _ σ) (s.postcompose I J f hf) hs α,
      s.cubeIntegral_postcompose I J f hf α]
  exact (smoothSingularCubeIntegral_extension σ s
    (chosenSimplexExtension_spec σ) (pullback I J f hf α)).symm

lemma integrationCochainMap_naturality (f : M → N) (hf : ContMDiff I J ∞ f) :
    integrationCochainMap J ≫ smoothSingularCochainPullback I J f hf =
      manifoldDeRhamPullback I J f hf ≫ integrationCochainMap I := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  change SmoothForm (M := N) J n at α
  apply simplicialCochain_ext (smoothSingularSet I) n
  intro σ
  change (((smoothSingularChainMap I J f hf).f n).hom.dualMap
    (simplexCochainLinear (smoothSingularSet J) n
      (fun τ => smoothSingularCubeIntegral τ) α))
      (simplexGenerator (smoothSingularSet I) n σ) =
    simplexCochainLinear (smoothSingularSet I) n
      (fun τ => smoothSingularCubeIntegral τ) (pullback I J f hf α)
        (simplexGenerator (smoothSingularSet I) n σ)
  rw [smoothSingularCochainPullback_generator]
  exact (simplexCochainLinear_generator (smoothSingularSet J) n
    (fun τ => smoothSingularCubeIntegral τ) α
      ((smoothSingularMap I J f hf).app _ σ)).trans
    ((smoothSingularCubeIntegral_map I J f hf σ α).trans
      (simplexCochainLinear_generator (smoothSingularSet I) n
        (fun τ => smoothSingularCubeIntegral τ) (pullback I J f hf α) σ).symm)

end CodexAIGC.MixedHodge.SmoothSingular
