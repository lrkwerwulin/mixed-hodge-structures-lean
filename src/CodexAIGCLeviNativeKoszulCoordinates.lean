import CodexAIGCLeviNativeMetricCoordinates
import CodexAIGCLeviNativeKoszulValuesSmooth
import CodexAIGCPositiveBilinearMusicalLocalInverse

/-! Prepared/unverified: actual local coefficients of the native Koszul
tensor, and smoothness derived on a genuine local-frame domain. -/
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

def nativeKoszulCoordinates (Y : Π x : M, TangentSpace I x) (x : M) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, ∑ j, CovariantDerivative.leviCivitaAuxInner I (e.localFrame b i) Y
    (e.localFrame b j) x •
      (b.coord i).toContinuousLinearMap.smulRight (b.coord j).toContinuousLinearMap

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
lemma nativeKoszulCoordinates_basis (Y : Π x : M, TangentSpace I x) (x : M) (i j : ι) :
    nativeKoszulCoordinates I e b Y x (b i) (b j) =
      CovariantDerivative.leviCivitaAuxInner I (e.localFrame b i) Y (e.localFrame b j) x := by
  classical
  simp [nativeKoszulCoordinates, ContinuousLinearMap.smulRight_apply,
    Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

lemma nativeKoszulCoordinates_contMDiffAt
    (Y : Π y : M, TangentSpace I y) (x : M) (hx : x ∈ e.baseSet)
    (hY : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y (Y y)) x) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (nativeKoszulCoordinates I e b Y) x := by
  classical
  apply contMDiffAt_finsetSum
  intro i _
  apply contMDiffAt_finsetSum
  intro j _
  exact (nativeKoszulValues_contMDiffAt I _ Y _ x
    (contMDiffAt_localFrame_of_mem ∞ e b i hx) hY
    (contMDiffAt_localFrame_of_mem ∞ e b j hx)).smul contMDiffAt_const
end CodexAIGC.MixedHodge.LeviMetricSmoothness

