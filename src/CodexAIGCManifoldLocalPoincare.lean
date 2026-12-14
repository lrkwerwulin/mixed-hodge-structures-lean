import CodexAIGCManifoldChartBallFormEquiv
import CodexAIGCModelOpenFormExteriorDerivative
import CodexAIGCLocalTranslatedPoincare

/-! Native positive-degree local Poincare on a finite-dimensional real
boundaryless manifold, by genuine chart-ball pullback and the actual
coordinate-domain quotient primitive theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace Set Metric
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open LocalDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

theorem manifoldClosedForm_locally_exact (x₀ : M) (n : ℕ)
    (α : SmoothForm (M := M) I (n+1)) (hclosed : exteriorDerivative I α = 0) :
    ∃ (U : Opens M) (_ : x₀ ∈ U) (β : SmoothForm (M := U) I n),
      exteriorDerivative I β =
        pullback I I (Subtype.val : U → M) contMDiff_subtype_val α := by
  obtain ⟨r,hr,hball⟩ := exists_manifoldChartBall I x₀
  let U := manifoldChartBallSource I x₀ r
  let B := manifoldChartBall I x₀ r
  let αU : SmoothForm (M := U) I (n+1) :=
    pullback I I (Subtype.val : U → M) contMDiff_subtype_val α
  have hαU : exteriorDerivative I αU = 0 := by
    rw [exteriorDerivative_pullback,hclosed]
    exact (pullbackLinear I I (n+2) (Subtype.val : U → M) contMDiff_subtype_val).map_zero
  let EChart (m : ℕ) := manifoldChartBallFormEquiv I x₀ r hball m
  let EDomain (m : ℕ) := modelOpenFormDomainEquiv B m
  let αB := EChart (n+1) αU
  have hαB : exteriorDerivative 𝓘(ℝ,E) αB = 0 := by
    rw [manifoldChartBallFormEquiv_d,hαU,map_zero]
  have hαQ : exteriorDerivativeOn B.isOpen.uniqueDiffOn (n+1) (EDomain (n+1) αB) = 0 := by
    rw [modelOpenFormDomainEquiv_d,hαB,map_zero]
  obtain ⟨βQ,hβQ⟩ := formOn_ball_poincare (extChartAt I x₀ x₀) hr n
    (EDomain (n+1) αB) hαQ
  let βB := (EDomain n).symm βQ
  have hβB : exteriorDerivative 𝓘(ℝ,E) βB = αB := by
    apply (EDomain (n+1)).injective
    rw [←modelOpenFormDomainEquiv_d]
    change exteriorDerivativeOn B.isOpen.uniqueDiffOn n
      ((EDomain n) ((EDomain n).symm βQ)) = (EDomain (n+1)) αB
    rw [LinearEquiv.apply_symm_apply]
    exact hβQ
  let β := (EChart n).symm βB
  refine ⟨U,manifoldChartBallSource_center I x₀ hr,β,?_⟩
  apply (EChart (n+1)).injective
  rw [←manifoldChartBallFormEquiv_d]
  change exteriorDerivative 𝓘(ℝ,E)
    ((EChart n) ((EChart n).symm βB)) = (EChart (n+1)) αU
  rw [LinearEquiv.apply_symm_apply]
  exact hβB

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
