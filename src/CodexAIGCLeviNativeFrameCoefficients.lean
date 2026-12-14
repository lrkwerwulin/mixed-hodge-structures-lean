import CodexAIGCUpstreamLeviCivita
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-! Prepared/unverified: genuine native manifold metric coefficients in
a local frame, their chart smoothness, and the coordinate metric pairing
of the already constructed Levi-Civita connection. No smoothness of that
connection is assumed. Local frames may have nonzero brackets. -/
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

def nativeFrameMetricCoefficient (i j : ι) (x : M) : ℝ :=
  inner ℝ (e.localFrame b i x) (e.localFrame b j x)

omit [FiniteDimensional ℝ E] [Fintype ι] in
lemma nativeFrameMetricCoefficient_contMDiffOn (i j : ι) :
    ContMDiffOn I 𝓘(ℝ) ∞ (nativeFrameMetricCoefficient I e b i j) e.baseSet := by
  have hi : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => TotalSpace.mk' E x (e.localFrame b i x)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet ∞ b i
  have hj : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => TotalSpace.mk' E x (e.localFrame b j x)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet ∞ b j
  exact ContMDiffOn.inner_bundle (IB := I) (F := E)
    (E := fun x : M => TangentSpace I x) hi hj

omit [FiniteDimensional ℝ E] [Fintype ι] in
lemma nativeFrameMetricCoefficient_contDiffOn_chart (i j : ι) (a : M) :
    ContDiffOn ℝ ∞
      (nativeFrameMetricCoefficient I e b i j ∘ (extChartAt I a).symm)
      ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' e.baseSet) := by
  have h := (contMDiffOn_iff.mp
    (nativeFrameMetricCoefficient_contMDiffOn I e b i j)).2 a (0 : ℝ)
  simpa only [mfld_simps, Function.comp_def] using h

lemma nativeLevi_frame_metric_coordinates
    (Y : Π x : M, TangentSpace I x) (x : M) (hx : x ∈ e.baseSet)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E y (Y y)) x) (i j : ι) :
    (∑ a, (e.basisAt b hx).repr
      (CovariantDerivative.leviCivitaConnection I M Y x (e.localFrame b i x)) a *
        nativeFrameMetricCoefficient I e b a j x) =
      CovariantDerivative.leviCivitaAuxInner I (e.localFrame b i) Y
        (e.localFrame b j) x := by
  have hi : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E y (e.localFrame b i y)) x :=
    (contMDiffAt_localFrame_of_mem ∞ e b i hx).mdifferentiableAt (by simp)
  have hj : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E y (e.localFrame b j y)) x :=
    (contMDiffAt_localFrame_of_mem ∞ e b j hx).mdifferentiableAt (by simp)
  have hp := CovariantDerivative.leviCivitaAux_apply_inner I hi hY hj
  change inner ℝ (CovariantDerivative.leviCivitaConnection I M Y x
    (e.localFrame b i x)) (e.localFrame b j x) = _ at hp
  rw [← (e.basisAt b hx).sum_repr
    (CovariantDerivative.leviCivitaConnection I M Y x (e.localFrame b i x))] at hp
  simpa only [sum_inner, real_inner_smul_left,
    e.localFrame_apply_of_mem_baseSet b hx, nativeFrameMetricCoefficient] using hp
end CodexAIGC.MixedHodge.LeviMetricSmoothness





