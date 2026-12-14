import CodexAIGCSec02ResidueSimplePole
import CodexAIGCHolomorphicChartRealization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology BigOperators

namespace CodexAIGC.Sec02ResidueEmptyIntersection

open MixedHodge.PetersSteenbrink.Ch04
open Sec02PointwiseResidueLaw Sec02ResiduePointValue Sec02OrderedResidueSlice
open Sec02ResidueSimplePole Sec02ResidueCoordinateContraction SimplePoleFixedChartProbe

variable {X : AnalyticManifold}

set_option maxHeartbeats 1200000 in
/-- The empty-intersection residue detects every logarithmic section.
This is the zero-weight case of the residue kernel calculation. -/
theorem eq_zero_of_zero_residue (D : SimpleNormalCrossingDivisor X) (q : ℕ) (V : Opens X.space)
    (R : LogarithmicForm D V ((∅ : Finset (Fin D.count)).card + q) →ₗ[ℂ]
      LogarithmicForm (intersectionBoundary D ∅).divisor (stratumOpen D ∅ V) q)
    (hR : Law D ∅ q V R)
    (a : LogarithmicForm D V ((∅ : Finset (Fin D.count)).card + q)) (hRa : R a = 0) : a = 0 := by
  let I : Finset (Fin D.count) := ∅
  let M := intersectionModel D I
  let E := intersectionBoundary D I
  have hI : I.card = 0 := Finset.card_empty
  haveI : IsEmpty (Fin I.card) := by rw [hI]; infer_instance
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) e
  · let y := e.val.symm z
    have hy : y ∈ V ⊓ D.openComplement := interior_subset hz.2
    let y' : intersectionSpace D I := ⟨y, by
      intro j hj
      simp [I] at hj⟩
    let t := M.underlying.symm y'
    have hy' : M.underlying t = y' := M.underlying.apply_symm_apply y'
    have hmap : M.map t = y := congrArg Subtype.val hy'
    have htComp : t ∈ E.divisor.openComplement := by
      intro htBad
      change t ∈ ⋃ k, E.divisor.component k at htBad
      obtain ⟨j, hj⟩ := mem_iUnion.mp htBad
      have hD : (M.underlying t).val ∈ D.component (E.labels j).val := (E.component_eq j t).mp hj
      rw [hy'] at hD
      exact hy.2 (mem_iUnion.mpr ⟨(E.labels j).val, hD⟩)
    have ht : t ∈ cleanOpen D I V := ⟨show M.map t ∈ V from hmap.symm ▸ hy.1, htComp⟩
    have htclean := clean_of_boundary_complement D I t htComp
    obtain ⟨c, hc⟩ := exists_cleanAdaptedChart D I (M.underlying t) htclean
    let g := c.adapted.chart
    let f := chart c
    let z₀ := g.val (M.map t)
    let N := a.val.val g
    have hg : M.map t ∈ g.val.source := c.adapted.contains
    have hf : t ∈ f.val.source := (source_iff c t).mpr hg
    have hV : M.map t ∈ V ⊓ D.openComplement := hmap.symm ▸ hy
    have hz₀ : z₀ ∈ chartDomain X (V ⊓ D.openComplement : Opens X.space) g :=
      HolomorphicChartRealization.value_mem g hV hg
    have hN : AnalyticAt ℂ N z₀ := a.val.property.2 g z₀ hz₀
    haveI : IsEmpty (Fin c.adapted.branches) := by rw [hc, hI]; infer_instance
    have hEq : ∀ᶠ w in 𝓝 z₀, localEquation c.adapted w ≠ 0 →
        N w = localEquation c.adapted w • a.val.val g w := by
      apply Eventually.of_forall
      intro w _
      have h : localEquation c.adapted w = 1 := by
        simp only [localEquation, Finset.univ_eq_empty, Finset.prod_empty]
      rw [h, one_smul]
    obtain ⟨b⟩ := Sec02ResidueLocalNumerator.exists_localNumerator D I q V a t ht.1 htclean
    have hvalue : value a t ht.1 htclean f = 0 := by
      apply ContinuousAlternatingMap.ext
      intro v
      rw [value_formula ht.1 htclean b f hf v]
      have hv := hR a t ht.1 htclean b f hf v
      rw [hRa] at hv
      exact hv.symm
    have hC := contract_numerator c a t ht hf hN hEq
    have hzero : N z₀ = 0 := by
      apply ContinuousAlternatingMap.ext
      intro u
      let v (j : Fin q) := sliceCast D I
        (CoordinateSliceFrame.project (bound c) (u (Fin.natAdd I.card j)))
      have hv (j : Fin q) : ambientEmbedding c (v j) = u (Fin.natAdd I.card j) := by
        change CoordinateSliceFrame.embed (bound c) ((sliceCast D I).symm (sliceCast D I
          (CoordinateSliceFrame.project (bound c) (u (Fin.natAdd I.card j))))) = _
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact CoordinateSliceFrame.embed_project _ _
          ((CoordinateSliceFrame.first_zero_iff _ _).mpr (fun i => isEmptyElim i))
      have hu : Fin.append (normal c) (fun j => ambientEmbedding c (v j)) = u := by
        funext i
        refine Fin.addCases (fun j => isEmptyElim j) (fun j => ?_) i
        rw [Fin.append_right, hv]
      have heval := congrArg (fun B : Alt M.analytic q => B v) hC
      change N z₀ (Fin.append (normal c) (fun j => ambientEmbedding c (v j))) =
        Sec02OrderedResidueBoundary.tailEquation c z₀ * value a t ht.1 htclean f v at heval
      rw [hu, hvalue, show (0 : Alt M.analytic q) v = 0 from rfl, mul_zero] at heval
      exact heval
    have hey : e.val y = z := e.val.right_inv hz.1
    have hgz : g.val y = z₀ := (congrArg g.val hmap).symm
    apply ContinuousAlternatingMap.ext
    intro v
    have htrans := a.val.property.1.2 e g y hz.2 (e.val.map_target hz.1) (hmap ▸ hg) v
    rw [hey, hgz] at htrans
    change a.val.val e z v = N z₀ _ at htrans
    rw [hzero] at htrans
    exact htrans
  · exact a.val.property.1.1 e z hz

#print axioms eq_zero_of_zero_residue

end CodexAIGC.Sec02ResidueEmptyIntersection
