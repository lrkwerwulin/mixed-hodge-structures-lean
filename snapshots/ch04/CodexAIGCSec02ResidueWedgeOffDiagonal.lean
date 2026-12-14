import CodexAIGCSec02ResidueWedgeSupport
import CodexAIGCSec02ResidueTopFaceCoefficient

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02ResidueWedgeOffDiagonal

open MixedHodge.PetersSteenbrink.Ch04
open Sec02PointwiseResidueLaw Sec02ResiduePointValue
open StacksLogLocalGenerationProbe (branches)
open SimplePoleFixedChartProbe

private theorem cast_numerator_data {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x) {U : Opens X.space}
    {p p' : ℕ} (hp : p = p') (a : LogarithmicForm D U p)
    (N : Coordinates X → Alt X p) {z₀ : Coordinates X}
    (ha : AnalyticAt ℂ N z₀)
    (hN : ∀ᶠ z in 𝓝 z₀, localEquation c z ≠ 0 →
      N z = localEquation c z • a.val.val c.chart z) (h0 : N z₀ = 0) :
    let a' := cast (congrArg (LogarithmicForm D U) hp) a
    let N' (z : Coordinates X) := cast (congrArg (Alt X) hp) (N z)
    AnalyticAt ℂ N' z₀ ∧
      (∀ᶠ z in 𝓝 z₀, localEquation c z ≠ 0 →
        N' z = localEquation c z • a'.val.val c.chart z) ∧ N' z₀ = 0 := by
  cases hp
  exact ⟨ha, hN, h0⟩

set_option maxHeartbeats 1250000 in
/-- The original local lift of an ordinary section on one intersection
has zero residue on any other intersection of the same cardinality. -/
theorem other_residue_zero {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {I J : Finset (Fin D.count)} {x : intersectionSpace D I}
    (c : IntersectionAdaptedChart D I x) {U : Opens X.space}
    (hU : (U : Set X.space) ⊆ c.adapted.chart.val.source)
    (hcard : I.card = J.card) (hDifferent : J ≠ I)
    {q : ℕ} (b : HolomorphicForm X U q)
    (R : LogarithmicForm D U (J.card + q) →ₗ[ℂ]
      LogarithmicForm (intersectionBoundary D J).divisor (stratumOpen D J U) q)
    (hR : Law D J q U R) :
    let a := (Sec02ResidueLeftLogWedge.weightSection c.adapted hU b (Fin.castLE c.enough)).val
    R (cast (congrArg (LogarithmicForm D U) (congrArg (· + q) hcard)) a) = 0 := by
  classical
  let a := (Sec02ResidueLeftLogWedge.weightSection c.adapted hU b (Fin.castLE c.enough)).val
  let hp : I.card + q = J.card + q := congrArg (· + q) hcard
  let a' := cast (congrArg (LogarithmicForm D U) hp) a
  have hnot : ¬ J ⊆ I := fun h => hDifferent (Finset.eq_of_subset_of_card_le h hcard.le)
  obtain ⟨i, hiJ, hiI⟩ := Finset.not_subset.mp hnot
  change R a' = 0
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  let M := intersectionModel D J
  by_cases hz : z ∈ chartDomain M.analytic (cleanOpen D J U) e
  · let t := e.val.symm z
    have ht : t ∈ cleanOpen D J U := interior_subset hz.2
    have he : t ∈ e.val.source := e.val.map_target hz.1
    have hez : e.val t = z := e.val.right_inv hz.1
    let y := M.map t
    have hsrc : y ∈ c.adapted.chart.val.source := hU ht.1
    have hJy : y ∈ D.component i := (M.underlying t).property i hiJ
    obtain ⟨j, hlabel, hzero⟩ := (c.adapted.component_equation i y hsrc).mp hJy
    let j₀ := Fin.castLE c.adapted.branches_le j
    have hj₀ : j₀ ∈ branches c.adapted := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hmissing (k : Fin I.card) :
        Fin.castLE c.adapted.branches_le (Fin.castLE c.enough k) ≠ j₀ := by
      intro h
      have h' := Fin.castLE_injective c.adapted.branches_le h
      apply hiI
      rw [← hlabel, ← h', c.first_labels k]
      exact orderedLabel_mem I k
    have hz₀ : c.adapted.chart.val y ∈ chartDomain X U c.adapted.chart :=
      HolomorphicChartRealization.value_mem c.adapted.chart ht.1 hsrc
    obtain ⟨N, hNa, hN, hN₀⟩ :=
      Sec02ResidueWedgeSupport.supported_numerator c.adapted hU b (Fin.castLE c.enough) hz₀
    have hdata := cast_numerator_data c.adapted hp a N hNa hN
      (hN₀ (c.adapted.chart.val y) j₀ hj₀ hmissing hzero)
    obtain ⟨n, s, hs⟩ := Sec02ResidueCoordinateFaces.exists_ordered_permutation c.adapted J (M.underlying t) hsrc
    have hraw := Sec02ResidueNumeratorPermutation.residue_zero_of_numerator_zero
      c.adapted s a' t ht hsrc n hs hdata.1 hdata.2.1 hdata.2.2 e he
    have hEq := Sec02ResidueTopFaceCoefficient.raw_eq_residue R hR a' t ht e he
    rw [← hez]
    exact hEq.symm.trans hraw
  · exact (R a').val.property.1.1 e z hz

#print axioms other_residue_zero

end CodexAIGC.Sec02ResidueWedgeOffDiagonal
