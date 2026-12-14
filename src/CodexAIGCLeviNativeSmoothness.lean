import CodexAIGCLeviNativeCoordinatesIdentification

/-! Prepared/unverified: native smoothness of the genuinely constructed
Levi-Civita connection, derived from the smooth Riemannian metric and the
actual Koszul/musical coordinate identities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Module Filter Topology
open scoped Bundle Manifold ContDiff InnerProductSpace
namespace CodexAIGC.MixedHodge.LeviMetricSmoothness
variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

section Coordinates
variable [Fintype ι]
  (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I) → M))
  [MemTrivializationAtlas e] (b : Basis ι ℝ E)

include b in
lemma nativeLeviCoordinates_contMDiffAt
    (Y : Π y : M, TangentSpace I y) (x : M) (hx : x ∈ e.baseSet)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y (Y y))) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (nativeLeviCoordinates I e Y) x := by
  have hB := (nativeMetricCoordinates_contMDiffOn I e b).contMDiffAt
    (e.open_baseSet.mem_nhds hx)
  have hi := positive_bilinear_inverse_contMDiffAt I
    (nativeMetricCoordinates I e b) x (nativeMetricCoordinates_positive I e b x hx) hB
  have hK := nativeKoszulCoordinates_contMDiffAt I e b Y x hx (hY x)
  apply (hi.clm_comp hK).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact nativeLeviCoordinates_eq_inverse_metric I e b Y y hy
    ((hY y).mdifferentiableAt (by simp))
end Coordinates

lemma nativeLevi_operator_section_contMDiff
    (Y : Π y : M, TangentSpace I y)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y (Y y))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y) y
        (CovariantDerivative.leviCivitaConnection I M Y y)) := by
  intro x
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  change ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
    (nativeLeviCoordinates I (trivializationAt E (TangentSpace I) x) Y) x
  exact nativeLeviCoordinates_contMDiffAt I _ (Module.finBasis ℝ E) Y x
    (mem_baseSet_trivializationAt E (TangentSpace I) x) hY

instance nativeLevi_contMDiffCovariantDerivative :
    CovariantDerivative.ContMDiffCovariantDerivative (CovariantDerivative.leviCivitaConnection I M) ∞ where
  contMDiff := by
    refine ⟨?_⟩
    intro Y hY
    have hs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun y => TotalSpace.mk' E y (Y y)) := by
      rw [← contMDiffOn_univ]
      simpa using hY
    exact (nativeLevi_operator_section_contMDiff I Y hs).contMDiffOn
end CodexAIGC.MixedHodge.LeviMetricSmoothness


