import CodexAIGCSimplicialCochainCocycles
import CodexAIGCManifoldChartBallMaps

/-! Actual affine coordinate segments in a chart ball extend smoothly
to a neighborhood of the standard one-simplex. Their endpoint formulas
give genuine local smooth paths, without a smoothing hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace Set Metric
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def barycentricLine (a b : E) (u : Fin 2 → ℝ) : E := u 0 • a + u 1 • b

lemma barycentricLine_contDiff (a b : E) : ContDiff ℝ ∞ (barycentricLine a b) :=
  ((_root_.contDiff_apply ℝ ℝ (0 : Fin 2)).smul contDiff_const).add
    ((_root_.contDiff_apply ℝ ℝ (1 : Fin 2)).smul contDiff_const)

lemma barycentricLine_mem_ball {a b c : E} {r : ℝ}
    (ha : a ∈ ball c r) (hb : b ∈ ball c r) (u : stdSimplex ℝ (Fin 2)) :
    barycentricLine a b u ∈ ball c r := by
  have hs : u 0 + u 1 = 1 := by
    simpa only [Fin.sum_univ_two] using! u.2.2
  exact (convex_ball c r) ha hb (u.2.1 0) (u.2.1 1) hs

variable [IsManifold I ∞ M] [I.Boundaryless]

def chartBallLineDomain (x₀ : M) (r : ℝ)
    (x y : manifoldChartBallSource I x₀ r) : Opens (Fin 2 → ℝ) :=
  ⟨barycentricLine (extChartAt I x₀ x) (extChartAt I x₀ y) ⁻¹'
      ball (extChartAt I x₀ x₀) r,
    isOpen_ball.preimage (barycentricLine_contDiff _ _).continuous⟩

def chartBallSmoothSimplex (x₀ : M) (r : ℝ)
    (hball : ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target)
    (x y : manifoldChartBallSource I x₀ r) : ExtendedSimplex (M := M) I 1 where
  neighborhood := chartBallLineDomain I x₀ r x y
  contains u := barycentricLine_mem_ball x.2.2 y.2.2 u
  extension u := manifoldChartBallInverse I x₀ r hball
    ⟨barycentricLine (extChartAt I x₀ x) (extChartAt I x₀ y) u,u.2⟩
  smooth := by
    have hg : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E) ∞
        (fun u : chartBallLineDomain I x₀ r x y =>
          (⟨barycentricLine (extChartAt I x₀ x) (extChartAt I x₀ y) u,u.2⟩ :
            manifoldChartBall I x₀ r)) := by
      apply (ContMDiff.subtypeVal_comp_iff (manifoldChartBall I x₀ r) _).mp
      exact (barycentricLine_contDiff _ _).contMDiff.comp contMDiff_subtype_val
    exact contMDiff_subtype_val.comp
      ((manifoldChartBallInverse_contMDiff I x₀ r hball).comp hg)

lemma chartBallSmoothSimplex_vertex_zero (x₀ : M) (r : ℝ)
    (hball : ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target)
    (x y : manifoldChartBallSource I x₀ r) :
    smoothSingularVertex (chartBallSmoothSimplex I x₀ r hball x y).smoothSimplex 0 = x := by
  unfold smoothSingularVertex ExtendedSimplex.smoothSimplex
  rw [ExtendedSimplex.singularSimplex_continuous]
  change (extChartAt I x₀).symm
    (barycentricLine (extChartAt I x₀ x) (extChartAt I x₀ y)
      (stdSimplex.vertex (S := ℝ) (0 : Fin 2))) = (x : M)
  simpa [barycentricLine,stdSimplex.vertex] using (extChartAt I x₀).left_inv x.2.1

lemma chartBallSmoothSimplex_vertex_one (x₀ : M) (r : ℝ)
    (hball : ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target)
    (x y : manifoldChartBallSource I x₀ r) :
    smoothSingularVertex (chartBallSmoothSimplex I x₀ r hball x y).smoothSimplex 1 = y := by
  unfold smoothSingularVertex ExtendedSimplex.smoothSimplex
  rw [ExtendedSimplex.singularSimplex_continuous]
  change (extChartAt I x₀).symm
    (barycentricLine (extChartAt I x₀ x) (extChartAt I x₀ y)
      (stdSimplex.vertex (S := ℝ) (1 : Fin 2))) = (y : M)
  simpa [barycentricLine,stdSimplex.vertex] using (extChartAt I x₀).left_inv y.2.1

lemma exists_local_smoothSingularPath (x₀ : M) :
    ∃ U : Opens M, x₀ ∈ U ∧ ∀ y : U,
      ∃ σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 1)),
        smoothSingularVertex σ 0 = x₀ ∧ smoothSingularVertex σ 1 = y := by
  obtain ⟨r,hr,hball⟩ := exists_manifoldChartBall I x₀
  refine ⟨manifoldChartBallSource I x₀ r,manifoldChartBallSource_center I x₀ hr,?_⟩
  intro y
  let x : manifoldChartBallSource I x₀ r :=
    ⟨x₀,manifoldChartBallSource_center I x₀ hr⟩
  refine ⟨(chartBallSmoothSimplex I x₀ r hball x y).smoothSimplex,?_,?_⟩
  · exact chartBallSmoothSimplex_vertex_zero I x₀ r hball x y
  · exact chartBallSmoothSimplex_vertex_one I x₀ r hball x y

end CodexAIGC.MixedHodge.SmoothSingular
