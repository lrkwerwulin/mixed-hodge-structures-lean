import CodexAIGCSmoothSingularOneIntegralLinear
import CodexAIGCSmoothSingularSimplicialSet
import CodexAIGCManifoldOpenInclusionDerivative

/-! Equal underlying continuous one-simplices give equal integrals. On
the common open interval their paths and actual smooth pullbacks coincide;
the endpoint set has measure zero. Thus no extension choice enters the
integral on the genuine smooth singular simplex subtype. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set TopologicalSpace CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

def oneSimplexInterior : Opens ℝ := ⟨Ioo 0 1,isOpen_Ioo⟩

omit [I.Boundaryless] in
theorem ExtendedSimplex.oneIntegral_eq_of_continuousSimplex_eq
    (s t : ExtendedSimplex (M := M) I 1)
    (hst : s.continuousSimplex I = t.continuousSimplex I)
    (α : SmoothForm (M := M) I 1) : s.oneIntegral α = t.oneIntegral α := by
  have hs : oneSimplexInterior ≤ s.intervalDomain :=
    fun _ hx => s.intervalDomain_contains (Ioo_subset_Icc_self hx)
  have ht : oneSimplexInterior ≤ t.intervalDomain :=
    fun _ hx => t.intervalDomain_contains (Ioo_subset_Icc_self hx)
  have hp : s.intervalPath ∘ Opens.inclusion hs = t.intervalPath ∘ Opens.inclusion ht := by
    funext x
    have h := congrArg
      (fun σ : C(stdSimplex ℝ (Fin 2), M) =>
        σ ((stdSimplexEquivIcc ℝ).symm ⟨x,Ioo_subset_Icc_self x.2⟩)) hst
    exact h
  have hforms : openFormRestriction 𝓘(ℝ, ℝ) hs 1
      (pullback 𝓘(ℝ, ℝ) I s.intervalPath s.intervalPath_contMDiff α) =
      openFormRestriction 𝓘(ℝ, ℝ) ht 1
        (pullback 𝓘(ℝ, ℝ) I t.intervalPath t.intervalPath_contMDiff α) := by
    change pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Opens.inclusion hs) (contMDiff_inclusion hs)
      (pullback 𝓘(ℝ, ℝ) I s.intervalPath s.intervalPath_contMDiff α) =
      pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Opens.inclusion ht) (contMDiff_inclusion ht)
        (pullback 𝓘(ℝ, ℝ) I t.intervalPath t.intervalPath_contMDiff α)
    rw [←pullback_comp,←pullback_comp]
    simp only [hp]
  unfold ExtendedSimplex.oneIntegral openIntervalFormIntegral
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  let y : oneSimplexInterior := ⟨x,hx⟩
  have h := congrArg (fun β : SmoothForm (M := oneSimplexInterior) 𝓘(ℝ, ℝ) 1 =>
    β y (fun _ => (1 : ℝ))) hforms
  rw [openFormRestriction_pointValue,openFormRestriction_pointValue] at h
  simp only [openIntervalFormCoefficient, modelNativeFormExtension,
    dif_pos (hs hx), dif_pos (ht hx)]
  convert h using 1 <;> rfl

def chosenOneSimplexExtension
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 1))) :
    ExtendedSimplex (M := M) I 1 := σ.2.choose

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem chosenOneSimplexExtension_spec
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 1))) :
    (chosenOneSimplexExtension σ).singularSimplex I = σ.1 := σ.2.choose_spec

def smoothSingularOneIntegral
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 1))) :
    SmoothForm (M := M) I 1 →ₗ[ℝ] ℝ := (chosenOneSimplexExtension σ).oneIntegralLinear

omit [I.Boundaryless] in
theorem smoothSingularOneIntegral_extension
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 1)))
    (s : ExtendedSimplex (M := M) I 1) (hs : s.singularSimplex I = σ.1)
    (α : SmoothForm (M := M) I 1) : smoothSingularOneIntegral σ α = s.oneIntegral α := by
  apply ExtendedSimplex.oneIntegral_eq_of_continuousSimplex_eq
  have h := (chosenOneSimplexExtension_spec σ).trans hs.symm
  have h' := congrArg
    (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk 1))) h
  exact ((chosenOneSimplexExtension σ).singularSimplex_continuous I).symm.trans
    (h'.trans (s.singularSimplex_continuous I))

end CodexAIGC.MixedHodge.SmoothSingular

