import CodexAIGCCh04Sec01StatementsCore
import CodexAIGCAlternatingCoordinateWedgeCoefficient
import CodexAIGCLogarithmicCoordinateWeight

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.LogarithmicWeightChartExpansion

open MixedHodge.PetersSteenbrink.Ch04
  AlternatingCoordinateWedgeCoefficient LogarithmicCoordinateWeight

variable {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space} {x : X.space}
  {c : AdaptedChart D x} {V : Set X.space}

def tupleBranches {p : ℕ} (c : AdaptedChart D x) (J : Fin p → Fin X.dimension) :
    Finset (Fin X.dimension) :=
  (coordinateSet J).filter fun j => j.val < c.branches

private theorem branches_remove {p : ℕ} (c : AdaptedChart D x)
    (J : Fin (p+1) → Fin X.dimension) (hJ : Function.Injective J) (r : Fin (p+1)) :
    tupleBranches c (J ∘ r.succAbove) = (tupleBranches c J).erase (J r) := by
  ext j
  simp only [tupleBranches, coordinateSet_remove J hJ r, Finset.mem_filter, Finset.mem_erase]
  tauto

private theorem dlog_eq (j : Fin X.dimension) (z : Coordinates X) :
    dlogCoordinate X j z =
      (z j)⁻¹ • RightWedgeAlternatize.one (ContinuousLinearMap.proj j) := by
  ext v
  rfl

/-- Evaluation of an original local logarithmic expression on the coordinate
basis has a finite coefficient expansion with the prescribed weight bound. -/
theorem normalized (z₀ : Coordinates X) (hz₀ : z₀ ∈ chartDomain X V c.chart) :
    ∀ {p m : ℕ} (e : LocalLogExpression c V p m)
      (J : Fin p → Fin X.dimension), Function.Injective J →
      Expansion (tupleBranches c J) m z₀ (fun z => e.evaluate z (coordinateTuple J)) := by
  intro p m e
  induction e with
  | ordinary p a =>
    intro J _
    let L := ContinuousAlternatingMap.apply ℂ (Coordinates X) ℂ (coordinateTuple J)
    have h : AnalyticAt ℂ (fun z => a.val c.chart z (coordinateTuple J)) z₀ :=
      (L.analyticAt (a.val c.chart z₀)).comp (a.property.2 c.chart z₀ hz₀)
    exact Expansion.of_analytic (tupleBranches c J) 0 h
  | add a b ha hb =>
    intro J hJ
    simpa only [LocalLogExpression.evaluate, ContinuousAlternatingMap.add_apply] using
      (ha J hJ).add (hb J hJ)
  | scale k a ha =>
    intro J hJ
    simpa only [LocalLogExpression.evaluate, ContinuousAlternatingMap.smul_apply, smul_eq_mul] using
      (ha J hJ).scale k
  | @logFactor p m i a ha =>
    intro J hJ
    let j := Fin.castLE c.branches_le i
    by_cases h : ∃ r, J r = j
    · obtain ⟨r, hr⟩ := h
      let K := J ∘ r.succAbove
      have hj : j ∈ tupleBranches c J := Finset.mem_filter.2
        ⟨Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩, i.isLt⟩
      have hb : tupleBranches c K = (tupleBranches c J).erase j := by
        rw [← hr]
        exact branches_remove c J hJ r
      have hjK : j ∉ tupleBranches c K := by rw [hb]; simp
      have hins : insert j (tupleBranches c K) = tupleBranches c J := by
        rw [hb, Finset.insert_erase hj]
      have hh := ha K (hJ.comp (Fin.succAboveEmb r).injective)
      let s : ℂ := (-1 : ℂ)^p * (-1 : ℂ)^r.val
      have hu := ((hh.scale s).append hjK)
      rw [hins] at hu
      have he : (fun z : Coordinates X => (LocalLogExpression.logFactor i a).evaluate z (coordinateTuple J)) =
          fun z => (z j)⁻¹ * (s * a.evaluate z (coordinateTuple K)) := by
        funext z
        have hv : r.removeNth (coordinateTuple J) = coordinateTuple K := rfl
        simp only [LocalLogExpression.evaluate, HolomorphicChartOperations.wedge_eq,
          dlog_eq, ComplexAlternatingWedge.wedge_smul_right, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul]
        rw [wedge_at (a.evaluate z) j J hJ r hr, hv]
        dsimp only [s]
        ring
      rw [he]
      exact hu
    · have hn : ∀ r, J r ≠ j := fun r e => h ⟨r, e⟩
      have he : (fun z : Coordinates X => (LocalLogExpression.logFactor i a).evaluate z (coordinateTuple J)) =
          fun _ => 0 := by
        funext z
        simp only [LocalLogExpression.evaluate, HolomorphicChartOperations.wedge_eq, dlog_eq,
          ComplexAlternatingWedge.wedge_smul_right, ContinuousAlternatingMap.smul_apply]
        rw [wedge_zero (a.evaluate z) j J hn, smul_zero]
      rw [he]
      exact Expansion.of_analytic (tupleBranches c J) _ analyticAt_const
  | increase a ha =>
    intro J hJ
    simpa only [LocalLogExpression.evaluate] using (ha J hJ).increase

#print axioms normalized

end CodexAIGC.LogarithmicWeightChartExpansion
