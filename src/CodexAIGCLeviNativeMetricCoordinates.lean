import CodexAIGCLeviNativeFrameCoefficients

/-! Prepared/unverified: an actual fixed-fiber bilinear metric assembled
from the native local-frame coefficients. Smoothness is obtained from
the native Riemannian class, not from a supplied coefficient-smoothness
assumption. Its matrix in the chosen basis is the original fiber metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Module
open scoped Bundle Manifold ContDiff InnerProductSpace
namespace CodexAIGC.MixedHodge.LeviMetricSmoothness
variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [Fintype ι]
  (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I) → M))
  [MemTrivializationAtlas e] (b : Basis ι ℝ E)

def nativeMetricCoordinates (x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, ∑ j, nativeFrameMetricCoefficient I e b i j x •
    (b.coord i).toContinuousLinearMap.smulRight (b.coord j).toContinuousLinearMap

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
lemma nativeMetricCoordinates_basis (x : M) (i j : ι) :
    nativeMetricCoordinates I e b x (b i) (b j) =
      nativeFrameMetricCoefficient I e b i j x := by
  classical
  simp [nativeMetricCoordinates, ContinuousLinearMap.smulRight_apply,
    Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

lemma nativeMetricCoordinates_contMDiffOn :
    ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (nativeMetricCoordinates I e b) e.baseSet := by
  classical
  apply contMDiffOn_finsetSum
  intro i _
  apply contMDiffOn_finsetSum
  intro j _
  exact (nativeFrameMetricCoefficient_contMDiffOn I e b i j).smul contMDiffOn_const

lemma nativeMetricCoordinates_contDiffOn_chart (a : M) :
    ContDiffOn ℝ ∞ (nativeMetricCoordinates I e b ∘ (extChartAt I a).symm)
      ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' e.baseSet) := by
  have h := (contMDiffOn_iff.mp (nativeMetricCoordinates_contMDiffOn I e b)).2 a
    (0 : E →L[ℝ] E →L[ℝ] ℝ)
  simpa only [mfld_simps, Function.comp_def] using h

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
lemma nativeMetricCoordinates_pullback (x : M) (hx : x ∈ e.baseSet) (u v : E) :
    nativeMetricCoordinates I e b x u v =
      inner ℝ ((e.continuousLinearEquivAt ℝ x hx).symm u)
        ((e.continuousLinearEquivAt ℝ x hx).symm v) := by
  let τ := (e.continuousLinearEquivAt ℝ x hx).symm
  let P := (innerSL ℝ).bilinearComp τ.toContinuousLinearMap τ.toContinuousLinearMap
  have hb (i j : ι) : nativeMetricCoordinates I e b x (b i) (b j) = P (b i) (b j) := by
    rw [nativeMetricCoordinates_basis]
    change inner ℝ (e.localFrame b i x) (e.localFrame b j x) =
      inner ℝ (τ (b i)) (τ (b j))
    rw [e.localFrame_apply_of_mem_baseSet b hx,
      e.localFrame_apply_of_mem_baseSet b hx]
    rfl
  have he : (nativeMetricCoordinates I e b x).toLinearMap = P.toLinearMap := by
    apply b.ext
    intro i
    apply ContinuousLinearMap.ext
    intro w
    have hj : (nativeMetricCoordinates I e b x (b i)).toLinearMap = (P (b i)).toLinearMap :=
      b.ext (hb i)
    exact DFunLike.congr_fun hj w
  exact congrArg (fun f : E →ₗ[ℝ] E →L[ℝ] ℝ => f u v) he

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
lemma nativeMetricCoordinates_positive (x : M) (hx : x ∈ e.baseSet)
    (u : E) (hu : u ≠ 0) : 0 < nativeMetricCoordinates I e b x u u := by
  rw [nativeMetricCoordinates_pullback I e b x hx]
  apply real_inner_self_pos.mpr
  exact fun h => hu ((e.continuousLinearEquivAt ℝ x hx).symm.injective
    (h.trans (map_zero _).symm))
end CodexAIGC.MixedHodge.LeviMetricSmoothness





