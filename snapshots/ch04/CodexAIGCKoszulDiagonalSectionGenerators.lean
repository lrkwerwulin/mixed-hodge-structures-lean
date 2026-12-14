import CodexAIGCKoszulDiagonalLocalGenerators
import CodexAIGCLogarithmicExpressionSections

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators Topology
open Filter TopologicalSpace

namespace CodexAIGC.KoszulDiagonalSectionGenerators

open MixedHodge.PetersSteenbrink.Ch04 LogarithmicTopWeightSplit
  KoszulBranchDlogNormalization LogarithmicZeroNormalDeterminant
  AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
  LogarithmicCoordinateWeight

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x)

/-- The finite complex linear combination of the original branch Phi values. -/
def combination (U : Opens X.space) (hU : (U : Set X.space) ⊆ c.chart.val.source)
    (m : ℕ) (k : ↥(faces c (m+1)) → Alt X 0) : LogarithmicForm D U (m+1) :=
  ∑ K : ↥(faces c (m+1)),
    (MixedHodge.TateComplexLattice.periodBase ^ ((m+1 : ℕ) : ℤ) * scalar (k K)) •
      koszulPhiValue D (m+1) (m+1) U (fun _ => 1)
        (fun i => branchClass D c U hU (KoszulDiagonalLocalGenerators.branchIndex c K i))

private def coordinateValue (U : Opens X.space) (p : ℕ) (z : Coordinates X) :
    LogarithmicForm D U p →ₗ[ℂ] Alt X p where
  toFun a := a.val.val c.chart z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem combination_value (U : Opens X.space) (hU : (U : Set X.space) ⊆ c.chart.val.source)
    (m : ℕ) (k : ↥(faces c (m+1)) → Alt X 0) (z : Coordinates X) :
    (combination c U hU m k).val.val c.chart z =
      ∑ K : ↥(faces c (m+1)),
        (MixedHodge.TateComplexLattice.periodBase ^ ((m+1 : ℕ) : ℤ) * scalar (k K)) •
          (koszulPhiValue D (m+1) (m+1) U (fun _ => 1)
            (fun i => branchClass D c U hU
              (KoszulDiagonalLocalGenerators.branchIndex c K i))).val.val c.chart z := by
  change coordinateValue c U (m+1) z (combination c U hU m k) = _
  rw [combination, map_sum]
  exact Finset.sum_congr rfl (fun K _ => map_smul (coordinateValue c U (m+1) z) _ _)

private theorem restrict_value {V U : Opens X.space} (h : U ≤ V) (p : ℕ)
    (a : LogarithmicForm D V p) {z : Coordinates X}
    (hz : z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.chart) :
    (logFormRestrict D h p a).val.val c.chart z = a.val.val c.chart z := by
  classical
  change (if z ∈ chartDomain X ((U : Set X.space) ∩ D.openComplement) c.chart
    then a.val.val c.chart z else 0) = _
  exact if_pos hz

private theorem degree_transport {n p : ℕ} (h : n = p)
    (P : (k : ℕ) → k = p → Prop) (hP : P n h) : P p rfl := by
  cases h
  exact hP

/-- Every actual diagonal quotient-cycle representative is locally the
specified finite branch Phi combination modulo the actual lower-weight
submodule of logarithmic sections. -/
theorem local_generation {m : ℕ} (V : Opens X.space) (hx : x ∈ V)
    (a : LogarithmicForm D V (m+1))
    (ha : LogWeightMembership D V (m+1) ((m+1 : ℕ) : ℤ) a)
    (hd : LogWeightMembership D V (m+1+1) (m : ℤ) (logFormDerivative D V _ a)) :
    ∃ (U : Opens X.space) (_ : x ∈ U) (hUV : (U : Set X.space) ⊆ (V : Set X.space))
        (hU : (U : Set X.space) ⊆ c.chart.val.source)
        (k : ↥(faces c (m+1)) → Alt X 0),
      (∀ K, ¬ LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) K → k K = 0) ∧
      LogWeightMembership D U (m+1) (m : ℤ)
        (logFormRestrict D hUV (m+1) a - combination c U hU m k) := by
  let P : (n : ℕ) → n = m+1 → Prop := fun n hn =>
    ∀ (a : LogarithmicForm D V n),
      LogWeightMembership D V n ((m+1 : ℕ) : ℤ) a →
      LogWeightMembership D V (n+1) (m : ℤ) (logFormDerivative D V n a) →
      ∃ (U : Opens X.space), x ∈ U ∧ U ≤ V ∧
        ∃ (hU : (U : Set X.space) ⊆ c.chart.val.source)
          (l : LocalLogExpression c U n m)
          (k : ↥(faces c (m+1)) → Alt X 0),
          (∀ K, ¬ LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) K → k K = 0) ∧
          ∀ z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.chart,
            cast (congrArg (Alt X) hn) (a.val.val c.chart z) =
              cast (congrArg (Alt X) hn) (l.evaluate z) +
                ∑ K : ↥(faces c (m+1)),
                  (MixedHodge.TateComplexLattice.periodBase ^ ((m+1 : ℕ) : ℤ) * scalar (k K)) •
                    (koszulPhiValue D (m+1) (m+1) U (fun _ => 1)
                      (fun i => branchClass D c U hU
                        (KoszulDiagonalLocalGenerators.branchIndex c K i))).val.val c.chart z
  have hP : P (0+(m+1)) (Nat.zero_add (m+1)) :=
    KoszulDiagonalLocalGenerators.local_generators (m := m) c V hx
  have hlocal : P (m+1) rfl := degree_transport (Nat.zero_add (m+1)) P hP
  obtain ⟨U,hxU,hUV,hU,l,k,hk,hmodel⟩ := hlocal a ha hd
  refine ⟨U,hxU,hUV,hU,k,hk,LogarithmicExpressionSections.has_weight c hU l ?_⟩
  intro z hz
  have hsub := map_sub (coordinateValue c U (m+1) z)
    (logFormRestrict D hUV (m+1) a) (combination c U hU m k)
  change (logFormRestrict D hUV (m+1) a - combination c U hU m k).val.val c.chart z =
    (logFormRestrict D hUV (m+1) a).val.val c.chart z -
      (combination c U hU m k).val.val c.chart z at hsub
  change (logFormRestrict D hUV (m+1) a - combination c U hU m k).val.val c.chart z = _
  rw [hsub, restrict_value c hUV (m+1) a hz, combination_value c U hU m k z]
  exact sub_eq_iff_eq_add.mpr (hmodel z hz)

private theorem branch_normals {m : ℕ} (K : ↥(faces c m)) :
    coordinateSet (normals c K) ⊆ branches c := by
  rw [coordinateSet_normals]
  exact face_subset c K

/-- The actual branch Phi combination can belong to the lower-weight
submodule near the center only when all its active-face coefficients vanish. -/
theorem coefficients_zero_of_lower (U : Opens X.space) (hx : x ∈ U)
    (hU : (U : Set X.space) ⊆ c.chart.val.source) (m : ℕ)
    (k : ↥(faces c (m+1)) → Alt X 0)
    (hk : ∀ K, ¬ LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) K → k K = 0)
    (hlower : LogWeightMembership D U (m+1) (m : ℤ) (combination c U hU m k)) :
    k = 0 := by
  obtain ⟨A,hxA,hAc,e,he⟩ := logWeight_expression_in_chart D hlower (by omega) hx c
  let W := U ⊓ A
  have hxW : x ∈ W := ⟨hx,hxA⟩
  have he' : ∃ e : LocalLogExpression c W (m+1) m,
      ∀ z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart,
        (combination c U hU m k).val.val c.chart z = e.evaluate z := by
    have h : ∃ e : LocalLogExpression c W (m+1) ((m : ℤ).toNat),
        ∀ z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart,
          (combination c U hU m k).val.val c.chart z = e.evaluate z := ⟨e,he⟩
    simpa only [Int.toNat_natCast] using h
  obtain ⟨e,he⟩ := he'
  have hlow (v : Fin (0+(m+1)) → Coordinates X) :
      Expansion (branches c) m (c.chart.val x)
        (fun z => LogarithmicNormalExpansion.sum (normals c) (fun K _ => k K) z v) := by
    let h := Nat.zero_add (m+1)
    let v' : Fin (m+1) → Coordinates X := v ∘ Fin.cast h.symm
    have hv : v' ∘ Fin.cast h = v := by
      funext j
      exact congrArg v (Fin.ext rfl)
    refine LogarithmicCorrectionCalculus.transfer
      (LogarithmicCommonDenominator.expression (c.chart.val x)
        (HolomorphicChartRealization.value_mem c.chart hxW c.contains) e v') ?_
    have hnear : ∀ᶠ z in 𝓝 (c.chart.val x), z ∈ chartDomain X W c.chart :=
      (HolomorphicChartRealization.domain_open (V := W) c.chart).mem_nhds
        (HolomorphicChartRealization.value_mem c.chart hxW c.contains)
    filter_upwards [hnear] with z hz hn
    have hne : localEquation c z ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      exact hn _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩)
    have hzW := LogarithmicLocalSections.domain_complement c hz hne
    have hzU : z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.chart :=
      ⟨hzW.1,interior_mono (Set.inter_subset_inter_left _ (show W ≤ U from inf_le_left)) hzW.2⟩
    have hmodel := KoszulDiagonalLocalGenerators.sum_value c U hU (m+1) k z hzU
    have hform := (he z hzW).symm.trans ((combination_value c U hU m k z).trans hmodel.symm)
    have hvalue := congrArg (fun f : Alt X (m+1) => f v') hform
    rw [LogarithmicCorrectionCalculus.cast_apply h] at hvalue
    exact hvalue.trans (congrArg
      (LogarithmicNormalExpansion.sum (normals c) (fun K _ => k K) z) hv)
  funext K
  by_cases hK : LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) K
  · exact LogarithmicDiagonalConstants.coefficient_zero (normals c) (normals_injective c)
      (normals_distinct c) k (branches c) (branch_normals c) hlow K hK
  · exact hk K hK

end CodexAIGC.KoszulDiagonalSectionGenerators

#print axioms CodexAIGC.KoszulDiagonalSectionGenerators.combination_value
#print axioms CodexAIGC.KoszulDiagonalSectionGenerators.local_generation
#print axioms CodexAIGC.KoszulDiagonalSectionGenerators.coefficients_zero_of_lower
