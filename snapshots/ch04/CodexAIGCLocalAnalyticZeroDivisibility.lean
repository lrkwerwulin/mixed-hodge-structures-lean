import CodexAIGCAnalyticCompactEvaluation
import CodexAIGCAnalyticFiberDivision
import CodexAIGCAnalyticFiberOrderBound
import CodexAIGCCircleEvaluation
import Mathlib.Topology.ContinuousMap.Units

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000

open Filter Metric Set
open scoped Topology ENNReal

namespace CodexAIGC.ComplexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def constantFamily (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    E →L[ℂ] C(K, E) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const K
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } 1 (by
    intro x
    exact (ContinuousMap.norm_le _ (by positivity)).2 (fun _ => by simp))

/-- If a holomorphic germ vanishes wherever a nontrivial holomorphic germ
vanishes, some power of the former is analytically divisible by the latter. -/
theorem exists_analytic_division_pow_of_zero_subset {f g : E → ℂ} {p : E}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (hn : ¬ ∀ᶠ x in 𝓝 p, f x = 0)
    (hz : ∀ᶠ x in 𝓝 p, f x = 0 → g x = 0) :
    ∃ n : ℕ, ∃ q : E → ℂ, AnalyticAt ℂ q p ∧
      ∀ᶠ x in 𝓝 p, f x * q x = g x ^ n := by
  classical
  by_cases hfp : f p = 0
  swap
  · refine ⟨1, fun x => g x / f x, hg.div hf hfp, ?_⟩
    filter_upwards [hf.continuousAt.eventually_ne hfp] with x hx
    simpa only [pow_one] using mul_div_cancel₀ (g x) hx
  obtain ⟨v, _, n, hO⟩ := exists_fiber_order_bound hf hfp hn
  let M (x : E) (w : ℂ) := x + w • v
  have hMp : M p 0 = p := by simp [M]
  have hM : Continuous (fun y : E × ℂ => M y.1 y.2) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hG (x : E) (w : ℂ) (ha : AnalyticAt ℂ g (M x w)) :
      AnalyticAt ℂ (fun z => g (M x z)) w :=
    ha.comp (f := M x) (analyticAt_const.add
      (((ContinuousLinearMap.id ℂ ℂ).smulRight v).analyticAt w))
  have hprod : ∀ᶠ y : E × ℂ in 𝓝 (p, 0),
      (AnalyticAt ℂ (fun w : ℂ => f (M y.1 w)) y.2 ∧
        analyticOrderAt (fun w : ℂ => f (M y.1 w)) y.2 ≤ (n : ℕ∞)) ∧
      AnalyticAt ℂ g (M y.1 y.2) ∧ (f (M y.1 y.2) = 0 → g (M y.1 y.2) = 0) := by
    have hgz := hg.eventually_analyticAt.and hz
    have hMc : ContinuousAt (fun y : E × ℂ => M y.1 y.2) (p, 0) := hM.continuousAt
    exact hO.and (hMc.tendsto.eventually (hMp.symm ▸ hgz))
  rw [nhds_prod_eq] at hprod
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hprod
  have hpO := hO.self_of_nhds
  have hpne : ∀ᶠ w in 𝓝[≠] (0 : ℂ), f (M p w) ≠ 0 := by
    apply hpO.1.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro h
    have htop := analyticOrderAt_eq_top.mpr h
    have ht : (⊤ : ℕ∞) ≤ (n : ℕ∞) := htop.symm ▸ hpO.2
    simp at ht
  obtain ⟨pf, rf, hpf⟩ := hf
  obtain ⟨pg, rg, hpg⟩ := hg
  obtain ⟨δ, _, hδ, hδr⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (lt_min hpf.r_pos hpg.r_pos)
  have hδpos : 0 < δ := ENNReal.ofReal_pos.mp hδ
  have hsmall : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ * ‖v‖ < δ :=
    (isOpen_lt (continuous_norm.mul continuous_const) continuous_const).mem_nhds (by
      change ‖(0 : ℂ)‖ * ‖v‖ < δ
      simpa using hδpos)
  have hB' : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ B := hB
  have hnear := hB'.and ((eventually_nhdsWithin_iff.mp hpne).and hsmall)
  obtain ⟨R, hR, hRball⟩ := nhds_basis_closedBall.eventually_iff.mp hnear
  have hRv : R * ‖v‖ < δ := by
    have hRmem : (R : ℂ) ∈ closedBall 0 R := by
      simp [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, abs_of_pos hR]
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] using (hRball hRmem).2.2
  let K := sphere (0 : ℂ) R
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) R)
  let Z : C(K, E) := ⟨fun z => (z : ℂ) • v, continuous_subtype_val.smul continuous_const⟩
  let L : E →L[ℂ] C(K, E) := constantFamily K
  let ell (x : E) := L x + Z
  have hL : AnalyticAt ℂ ell p := (L.analyticAt p).add analyticAt_const
  have hZ : ‖Z‖ < δ := by
    have hb : ‖Z‖ ≤ R * ‖v‖ := (ContinuousMap.norm_le _ (by positivity)).2 (by
      intro z
      have he : ‖(z : ℂ)‖ = R := by simpa only [K, mem_sphere, dist_zero_right] using z.property
      change ‖(z : ℂ) • v‖ ≤ _
      rw [norm_smul, he])
    exact hb.trans_lt hRv
  have hLnorm : ‖ell p - ContinuousMap.const K p‖ₑ < ENNReal.ofReal δ := by
    have he : ell p - ContinuousMap.const K p = Z := by
      change ContinuousMap.const K p + Z - ContinuousMap.const K p = Z
      abel
    rw [he, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hδpos).mpr hZ
  have hLf : ell p ∈ eball (ContinuousMap.const K p) rf := by
    rw [mem_eball, edist_eq_enorm_sub]
    exact hLnorm.trans (hδr.trans_le (min_le_left _ _))
  have hLg : ell p ∈ eball (ContinuousMap.const K p) rg := by
    rw [mem_eball, edist_eq_enorm_sub]
    exact hLnorm.trans (hδr.trans_le (min_le_right _ _))
  obtain ⟨F, hF, hFe⟩ := exists_analytic_compact_evaluation K hpf
  obtain ⟨G, hG', hGe⟩ := exists_analytic_compact_evaluation K hpg
  have hFA : AnalyticAt ℂ (F ∘ ell) p := (hF _ hLf).comp hL
  have hGA : AnalyticAt ℂ (G ∘ ell) p := (hG' _ hLg).comp hL
  have hFu : IsUnit (F (ell p)) := (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr (by
    intro z
    have hzw := z.property
    rw [hFe _ hLf z]
    change f (M p z) ≠ 0
    exact (hRball (sphere_subset_closedBall hzw)).2.1
      (ne_of_mem_sphere hzw hR.ne'))
  let quotient (x : E) : C(K, ℂ) := (G (ell x)) ^ n * Ring.inverse (F (ell x))
  have hQA : AnalyticAt ℂ quotient p := (hGA.pow n).mul
    (AnalyticAt.comp (f := F ∘ ell) (analyticOnNhd_inverse (𝕜 := ℂ) _ hFu) hFA)
  let C := circleEvaluation R hR
  refine ⟨n, fun x => C (quotient x), (C.analyticAt _).comp hQA, ?_⟩
  have heF := hL.continuousAt.tendsto.eventually (isOpen_eball.mem_nhds hLf)
  have heG := hL.continuousAt.tendsto.eventually (isOpen_eball.mem_nhds hLg)
  have heU : ∀ᶠ x in 𝓝 p, IsUnit (F (ell x)) :=
    hFA.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds hFu)
  filter_upwards [hA, heF, heG, heU] with x hx hxF hxG hxU
  have hfiber (w : ℂ) (hw : w ∈ closedBall 0 R) :
      (AnalyticAt ℂ (fun u : ℂ => f (M x u)) w ∧
        analyticOrderAt (fun u : ℂ => f (M x u)) w ≤ (n : ℕ∞)) ∧
      AnalyticAt ℂ g (M x w) ∧ (f (M x w) = 0 → g (M x w) = 0) := by
    have hmem : (x, w) ∈ A ×ˢ B := ⟨hx, (hRball hw).1⟩
    exact hAB hmem
  obtain ⟨q, hq, hqeq⟩ := exists_analytic_quotient_of_order_bound n
    (fun w hw => (hfiber w hw).1.1)
    (fun w hw => hG x w (hfiber w hw).2.1)
    (fun w hw => (hfiber w hw).1.2)
    (fun w hw => (hfiber w hw).2.2)
  have hqC : C (quotient x) = q 0 := circleEvaluation_eq_of_analytic hR hq _ (by
    intro z
    have hzw := z.property
    have ht : f (M x z) ≠ 0 := by
      change f (ell x z) ≠ 0
      rw [← hFe _ hxF z]
      exact (ContinuousMap.isUnit_iff_forall_ne_zero _).mp hxU z
    apply mul_left_cancel₀ ht
    have hinv := congrArg (fun a : C(K, ℂ) => a z) (Ring.mul_inverse_cancel _ hxU)
    change F (ell x) z * Ring.inverse (F (ell x)) z = 1 at hinv
    rw [hFe _ hxF z] at hinv
    change f (M x z) * Ring.inverse (F (ell x)) z = 1 at hinv
    have hGe' : G (ell x) z = g (M x z) := hGe _ hxG z
    change f (M x z) * ((G (ell x) z) ^ n * Ring.inverse (F (ell x)) z) =
      f (M x z) * q z
    rw [mul_left_comm, hinv, mul_one, hGe']
    exact (hqeq _ (sphere_subset_closedBall hzw)).symm)
  rw [hqC]
  simpa only [M, zero_smul, add_zero] using hqeq 0 (mem_closedBall_self hR.le)

#print axioms exists_analytic_division_pow_of_zero_subset

end CodexAIGC.ComplexAnalysis
