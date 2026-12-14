import CodexAIGCPetersSteenbrinkCh04Sec02Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set TopologicalSpace
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

def stratumOpen {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (I : Finset (Fin D.count)) (V : Opens X.space) :
    Opens (intersectionModel D I).analytic.space :=
  Opens.comap (intersectionModel D I).map.hom V

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.Sec02PointwiseResidueLaw

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
  (I : Finset (Fin D.count)) (q : ℕ) (V : Opens X.space)

/-- A local numerator of the ambient logarithmic form at a point of the clean stratum. -/
structure LocalNumerator (a : LogarithmicForm D V (I.card + q))
    (y : (intersectionModel D I).analytic.space) where
  chart : IntersectionAdaptedChart D I ((intersectionModel D I).underlying y)
  branch_count : chart.adapted.branches = I.card
  openSet : Opens X.space
  openSet_le : openSet ≤ V
  point_mem : (intersectionModel D I).map y ∈ openSet
  openSet_in_chart : (openSet : Set X.space) ⊆ chart.adapted.chart.val.source
  numerator : HolomorphicForm X openSet (I.card + q)
  numerator_eq : ∀ z ∈ chartDomain X (openSet ⊓ D.openComplement) chart.adapted.chart,
    numerator.val chart.adapted.chart z =
      (∏ i : Fin I.card, z (Fin.castLE (le_trans chart.enough chart.adapted.branches_le) i)) •
        a.val.val chart.adapted.chart z

/-- The left normal factors are ordered by the labels of the intersection. The ambient
numerator may be taken on any sufficiently small open neighborhood of the evaluation point. -/
def Law (L : LogarithmicForm D V (I.card + q) →ₗ[ℂ]
    LogarithmicForm (intersectionBoundary D I).divisor (stratumOpen D I V) q) : Prop :=
  ∀ (a : LogarithmicForm D V (I.card + q)) (y : (intersectionModel D I).analytic.space),
    (intersectionModel D I).map y ∈ V →
    (intersectionModel D I).underlying y ∈ cleanIntersectionSet D I →
    ∀ (b : LocalNumerator D I q V a y)
      (e : Chart (intersectionModel D I).analytic), y ∈ e.val.source →
      ∀ (v : Fin q → Coordinates (intersectionModel D I).analytic),
        (L a).val.val e (e.val y) v =
          b.numerator.val b.chart.adapted.chart
            (b.chart.adapted.chart.val ((intersectionModel D I).map y))
            (Fin.addCases
              (fun i : Fin I.card => Pi.single
                (Fin.castLE (le_trans b.chart.enough b.chart.adapted.branches_le) i) 1)
              (fun j : Fin q => fderiv ℂ (fun z => b.chart.adapted.chart.val
                ((intersectionModel D I).map (e.val.symm z))) (e.val y) (v j)))

theorem clean_of_boundary_complement (y : (intersectionModel D I).analytic.space)
    (hy : y ∈ (intersectionBoundary D I).divisor.openComplement) :
    (intersectionModel D I).underlying y ∈ cleanIntersectionSet D I := by
  let E := intersectionBoundary D I
  change y ∉ ⋃ j, E.divisor.component j at hy
  change ¬ ∃ j : Fin D.count, j ∉ I ∧ ((intersectionModel D I).underlying y).val ∈ D.component j
  rintro ⟨j,hj,hmem⟩
  let k := E.labels.symm ⟨j,hj⟩
  have hlabel : E.labels k = ⟨j,hj⟩ := E.labels.apply_symm_apply ⟨j,hj⟩
  have hk : y ∈ E.divisor.component k := (E.component_eq k y).mpr (by simpa only [hlabel] using hmem)
  exact hy (Set.mem_iUnion.mpr ⟨k,hk⟩)

set_option maxHeartbeats 390000 in
theorem unique
    (localNumerator : ∀ (a : LogarithmicForm D V (I.card + q))
      (y : (intersectionModel D I).analytic.space),
      (intersectionModel D I).map y ∈ V →
      (intersectionModel D I).underlying y ∈ cleanIntersectionSet D I →
      Nonempty (LocalNumerator D I q V a y))
    (L R : LogarithmicForm D V (I.card + q) →ₗ[ℂ]
      LogarithmicForm (intersectionBoundary D I).divisor (stratumOpen D I V) q)
    (hL : Law D I q V L) (hR : Law D I q V R) : L = R := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  let X' := (intersectionModel D I).analytic
  let U := (stratumOpen D I V : Set X'.space) ∩ (intersectionBoundary D I).divisor.openComplement
  by_cases hz : z ∈ chartDomain X' U e
  · let y := e.val.symm z
    have hy : y ∈ U := interior_subset hz.2
    have hyV : (intersectionModel D I).map y ∈ V := hy.1
    have hyClean := clean_of_boundary_complement D I y hy.2
    obtain ⟨b⟩ := localNumerator a y hyV hyClean
    have hye : y ∈ e.val.source := e.val.map_target hz.1
    have he : e.val y = z := e.val.right_inv hz.1
    apply ContinuousAlternatingMap.ext
    intro v
    exact he ▸ ((hL a y hyV hyClean b e hye v).trans (hR a y hyV hyClean b e hye v).symm)
  · rw [(L a).val.property.1.1 e z hz, (R a).val.property.1.1 e z hz]

end CodexAIGC.Sec02PointwiseResidueLaw

#print axioms CodexAIGC.Sec02PointwiseResidueLaw.unique

