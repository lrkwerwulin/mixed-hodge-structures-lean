import CodexAIGCSec02ResidueLeftLogWedge
import CodexAIGCSec02ResidueNormalizedDerivative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology BigOperators

namespace CodexAIGC.Sec02ResidueWedgeSupport

open MixedHodge.PetersSteenbrink.Ch04
open AlternatingCoordinateExpansion ComplexAlternatingWedge
open ContinuousAlternatingMap (alternatizeUncurryFin_apply)
open Sec02ResidueNormalInsertion Sec02ResidueSaturatedWeight Sec02ResidueLowerWeight
open Sec02ResidueNormalizedDerivative ComplexAnalysis CoordinatePoleIdentity
open StacksLogLocalGenerationProbe (branches)
open SimplePoleFixedChartProbe

private theorem prepend_zero_in_slot {d p : ℕ} {u : E d} (L : E d →L[ℂ] ℂ) (A : Alt p (E d))
    (hL : L u = 0) (hA : ∀ v : Fin p → E d, ∀ i, v i = u → A v = 0)
    (v : Fin (p+1) → E d) (i : Fin (p+1)) (hi : v i = u) : prepend L A v = 0 := by
  rw [prepend_eq, alternatizeUncurryFin_apply]
  apply Finset.sum_eq_zero
  intro j _
  change (-1 : ℤ)^j.val • (L (v j) * A (j.removeNth v)) = 0
  by_cases hji : j = i
  · rw [hji, hi, hL, zero_mul, smul_zero]
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hji)
    have hv : (j.removeNth v) k = u := by
      change v (j.succAbove k) = u
      rwa [hk]
    rw [hA _ k hv, mul_zero, smul_zero]

private theorem cast_preserves_slot_zero {d p p' : ℕ} {u : E d} (h : p = p')
    (A : Alt p (E d)) (hA : ∀ v : Fin p → E d, ∀ i, v i = u → A v = 0) :
    ∀ v : Fin p' → E d, ∀ i, v i = u → (cast (congrArg (fun n => Alt n (E d)) h) A) v = 0 := by
  cases h
  exact hA

private theorem prependAll_zero_in_slot {d q : ℕ} {u : E d} (A : Alt q (E d))
    (hA : ∀ v : Fin q → E d, ∀ i, v i = u → A v = 0) :
    ∀ (m : ℕ) (L : Fin m → E d →L[ℂ] ℂ), (∀ j, L j u = 0) →
      ∀ v : Fin (m+q) → E d, ∀ i, v i = u → prependAll A L v = 0 := by
  intro m
  induction m with
  | zero =>
    intro L _
    exact cast_preserves_slot_zero (Nat.zero_add q).symm A hA
  | succ m ih =>
    intro L hL
    change ∀ v i, v i = u →
      (cast (congrArg (fun n => Alt n (E d)) (Nat.succ_add m q).symm)
        (prepend (L 0) (prependAll A (Fin.tail L)))) v = 0
    exact cast_preserves_slot_zero (Nat.succ_add m q).symm _
      (prepend_zero_in_slot (L 0) _ (hL 0) (ih (Fin.tail L) (fun j => hL j.succ)))

set_option maxHeartbeats 1000000 in
/-- A left wedge with displayed logarithmic factors has a numerator
vanishing when a branch outside those factors has coordinate zero. -/
theorem supported_numerator {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x) {U : Opens X.space}
    (hU : (U : Set X.space) ⊆ c.chart.val.source) {q m : ℕ}
    (b : HolomorphicForm X U q) (J : Fin m → Fin c.branches)
    {z₀ : Coordinates X} (hz₀ : z₀ ∈ chartDomain X U c.chart) :
    ∃ N : Coordinates X → Alt X (m + q),
      AnalyticAt ℂ N z₀ ∧
      (∀ᶠ z in 𝓝 z₀, localEquation c z ≠ 0 →
        N z = localEquation c z • (Sec02ResidueLeftLogWedge.weightSection c hU b J).val.val.val c.chart z) ∧
      ∀ (z : Coordinates X) (j : Fin X.dimension), j ∈ branches c →
        (∀ i, Fin.castLE c.branches_le (J i) ≠ j) → z j = 0 → N z = 0 := by
  classical
  let S := branches c
  let e := Sec02ResidueLeftLogWedge.expression c b J
  let T (z : Coordinates X) := logCoordinateScaling S z
  let A (z : Coordinates X) := scaledExpression (T z) e z
  let N := LogCoordinateTransport.clear S A
  refine ⟨N, LogCoordinateTransport.clear_analytic S
    (scaledExpression_analyticAt e T hz₀ (logCoordinateScaling_analytic S _)), ?_, ?_⟩
  · have hS (z : Coordinates X) : product S z = localEquation c z := by
      simp only [S, product, branches, localEquation]
      rw [Finset.prod_image]
      intro i _ j _ hij
      exact Fin.castLE_injective c.branches_le hij
    have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ chartDomain X U c.chart :=
      (c.chart.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hz₀
    filter_upwards [hnear] with z hz hne
    have hne' : product S z ≠ 0 := by rwa [hS z]
    have hdom : z ∈ chartDomain X (U ⊓ D.openComplement : Opens X.space) c.chart := by
      refine ⟨hz.1, ?_⟩
      change c.chart.val.symm z ∈ interior ((U ⊓ D.openComplement : Opens X.space) : Set X.space)
      rw [(U ⊓ D.openComplement).isOpen.interior_eq]
      exact ⟨interior_subset hz.2, (equation_ne_iff D c z hz.1).mp hne⟩
    have hn := normalizedExpression_eq_pullback e z hne'
    have haEval := LogarithmicExpressionSections.evaluate c hU e z hdom
    change _ = _ • (LogarithmicExpressionSections.sectionValue c hU e).val.val c.chart z
    rw [haEval]
    change LogCoordinateTransport.clear S A z = _
    rw [LogCoordinateTransport.clear_eq S A z hne', weight_of_normalized S z hne' (fun v => by
      rw [show A z = normalizedExpression e z from scaledExpression_normalized e z, hn] <;> rfl), hS z]
  · intro z j hj hjJ hz
    let u : Coordinates X := Pi.single j 1
    have hTu : T z u = 0 := by
      funext i
      change logCoordinateScaling S z u i = 0
      rw [logCoordinateScaling_apply]
      by_cases hi : i = j
      · subst i
        rw [if_pos hj, hz, zero_mul]
      · have hu : u i = 0 := by
          change (Pi.single j 1 : Coordinates X) i = 0
          rw [Pi.single_eq_of_ne hi]
        rw [hu, mul_zero]
    let L (i : Fin m) : Coordinates X →L[ℂ] ℂ := ContinuousLinearMap.proj (Fin.castLE c.branches_le (J i))
    have hL (i : Fin m) : L i u = 0 := by
      change (Pi.single j 1 : Coordinates X) (Fin.castLE c.branches_le (J i)) = 0
      rw [Pi.single_eq_of_ne (hjJ i)]
    have hB (v : Fin q → Coordinates X) (i : Fin q) (hi : v i = u) :
        ((b.val c.chart z).compContinuousLinearMap (T z)) v = 0 := by
      have hw : T z (v i) = 0 := hi.symm ▸ hTu
      exact (b.val c.chart z).toAlternatingMap.map_coord_zero i hw
    have hA (v : Fin (m+q) → Coordinates X) (i : Fin (m+q)) (hi : v i = u) : A z v = 0 := by
      change scaledExpression (T z) (Sec02ResidueLeftLogWedge.expression c b J) z v = 0
      rw [Sec02ResidueLeftLogWedge.scaled_expression]
      exact prependAll_zero_in_slot _ hB m L hL v i hi
    change LogCoordinateTransport.clear S A z = 0
    rw [LogCoordinateTransport.clear]
    apply Finset.sum_eq_zero
    intro K _
    have hcoef : product (LogCoordinateBasis.omitted S K) z *
        A z (fun a => Pi.single (K.val a) 1) = 0 := by
      by_cases hK : j ∈ Set.range K.val
      · obtain ⟨i, hi⟩ := hK
        have h := hA (fun a => Pi.single (K.val a) 1) i (by rw [hi])
        rw [h, mul_zero]
      · have hP : product (LogCoordinateBasis.omitted S K) z = 0 :=
          Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hj, hK⟩) hz
        rw [hP, zero_mul]
    apply ContinuousAlternatingMap.ext
    intro v
    change (product (LogCoordinateBasis.omitted S K) z *
      A z (fun a => Pi.single (K.val a) 1)) * CoordinateDeterminantWedge.determinant K.val v = 0
    rw [hcoef, zero_mul]

#print axioms supported_numerator

end CodexAIGC.Sec02ResidueWedgeSupport
