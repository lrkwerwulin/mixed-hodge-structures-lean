import CodexAIGCAnalyticCoordinateDivision
import CodexAIGCAnalyticSliceZero
import Mathlib.Analysis.Analytic.Order

noncomputable section
set_option autoImplicit false

open Filter Set Metric
open scoped Topology

namespace CodexAIGC.AnalyticCoordinateFactorization

private theorem zero_of_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {f g : E → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : ∀ᶠ z in 𝓝 x, f z * g z = 0) :
    (∀ᶠ z in 𝓝 x, f z = 0) ∨ (∀ᶠ z in 𝓝 x, g z = 0) := by
  by_cases hz : ∀ᶠ z in 𝓝 x, f z = 0
  · exact Or.inl hz
  right
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hf.eventually_analyticAt.and hg.eventually_analyticAt).and h)
  have hnot : ∃ᶠ z in 𝓝 x, f z ≠ 0 := by
    intro he
    exact hz (he.mono fun _ h => not_ne_iff.mp h)
  obtain ⟨w, hfw, hw⟩ := (hnot.and_eventually (ball_mem_nhds x hr)).exists
  have hfn := ((hball hw).1.1.continuousAt.eventually_ne hfw).and (isOpen_ball.mem_nhds hw)
  have hgz : g =ᶠ[𝓝 w] fun _ => 0 := hfn.mono (fun z hz =>
    (mul_eq_zero.mp (hball hz.2).2).resolve_left hz.1)
  have hga : AnalyticOnNhd ℂ g (ball x r) := fun z hz => (hball hz).1.2
  exact (show ∀ᶠ z in 𝓝 x, z ∈ ball x r from ball_mem_nhds x hr).mono
    (hga.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected hw hgz)

private theorem zero_factor {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {ι : Type} (S : Finset ι) (g : ι → E → ℂ)
    (hg : ∀ i ∈ S, AnalyticAt ℂ (g i) x)
    (hprod : ∀ᶠ z in 𝓝 x, (∏ i ∈ S, g i z) = 0) :
    ∃ i ∈ S, ∀ᶠ z in 𝓝 x, g i z = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ((one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa only [Finset.prod_empty] using hprod.self_of_nhds)).elim
  | insert i S hi ih =>
    have hprod' : ∀ᶠ z in 𝓝 x, g i z * (∏ j ∈ S, g j z) = 0 := by
      simpa only [Finset.prod_insert hi] using hprod
    have hS : ∀ j ∈ S, AnalyticAt ℂ (g j) x :=
      fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rcases zero_of_mul (hg i (Finset.mem_insert_self i S))
      (Finset.analyticAt_fun_prod _ hS) hprod' with h | h
    · exact ⟨i, Finset.mem_insert_self i S, h⟩
    · obtain ⟨j, hj, hz⟩ := ih hS h
      exact ⟨j, Finset.mem_insert_of_mem hj, hz⟩

abbrev E (d : ℕ) := Fin d → ℂ

private def ray {d : ℕ} (x : E d) (t : ℂ) : E d := x + t • (1 : E d)

private theorem ray_analytic {d : ℕ} (x : E d) :
    AnalyticAt ℂ (ray x) 0 := by
  unfold ray
  fun_prop

private theorem ray_zero {d : ℕ} (x : E d) : ray x 0 = x := by simp [ray]

private theorem ray_punctured {d : ℕ} (S : Finset (Fin d)) {x : E d} {f : E d → ℂ}
    (hx : ∀ i ∈ S, x i = 0)
    (hoff : ∀ᶠ z in 𝓝 x, (∀ i ∈ S, z i ≠ 0) → f z ≠ 0) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, f (ray x t) ≠ 0 := by
  have h := (ray_analytic x).continuousAt.tendsto
  rw [ray_zero] at h
  have ht : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := eventually_mem_nhdsWithin
  filter_upwards [(h.eventually hoff).filter_mono nhdsWithin_le_nhds, ht] with t ht hne
  apply ht
  intro i hi
  simpa only [ray, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    hx i hi, zero_add] using hne

private theorem hyperplane_zero {d : ℕ} (S : Finset (Fin d)) {x : E d} {f : E d → ℂ}
    (hx : ∀ i ∈ S, x i = 0) (hf : AnalyticAt ℂ f x) (hzero : f x = 0)
    (hoff : ∀ᶠ z in 𝓝 x, (∀ i ∈ S, z i ≠ 0) → f z ≠ 0) :
    ∃ i ∈ S, ∀ᶠ z in 𝓝 x, z i = 0 → f z = 0 := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and hoff)
  have hz := AnalyticSliceZero.eventually_exists isOpen_ball (mem_ball_self hr)
    (fun z hz => (hball hz).1) hzero (ray_punctured S hx hoff)
  let cut (i : Fin d) (z : E d) := ray z (-(z i))
  let g (i : Fin d) (z : E d) : ℂ := f (cut i z)
  have hga (i : Fin d) (hi : i ∈ S) : AnalyticAt ℂ (g i) x := by
    have hcut : cut i x = x := by simp [cut, ray, hx i hi]
    have hproj : AnalyticAt ℂ (fun z : E d => z i) x :=
      (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).analyticAt _
    have hcut' : AnalyticAt ℂ (cut i) x := by
      change AnalyticAt ℂ (fun z : E d => z + (-(z i)) • (1 : E d)) x
      exact analyticAt_id.add (hproj.neg.smul analyticAt_const)
    exact hf.comp_of_eq hcut' hcut
  have hg0 : ∀ᶠ z in 𝓝 x, (∏ i ∈ S, g i z) = 0 := by
    filter_upwards [hz] with z hz
    obtain ⟨t, ht, ht0⟩ := hz
    have hi : ∃ i ∈ S, (ray z t) i = 0 := by
      by_contra hnone
      push Not at hnone
      exact (hball ht).2 hnone ht0
    obtain ⟨i, hi, hzi⟩ := hi
    have ht' : t = -(z i) := by
      change (z + t • (1 : E d)) i = 0 at hzi
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hzi
      exact eq_neg_of_add_eq_zero_right hzi
    apply Finset.prod_eq_zero hi
    change f (ray z (-(z i))) = 0
    rw [← ht']
    exact ht0
  obtain ⟨i, hi, h⟩ := zero_factor S g hga hg0
  refine ⟨i, hi, h.mono ?_⟩
  intro z hz hzi
  simpa only [g, cut, hzi, neg_zero, ray_zero] using hz

private theorem ray_order_ne_top {d : ℕ} (S : Finset (Fin d)) {x : E d} {f : E d → ℂ}
    (hx : ∀ i ∈ S, x i = 0)
    (hoff : ∀ᶠ z in 𝓝 x, (∀ i ∈ S, z i ≠ 0) → f z ≠ 0) :
    analyticOrderAt (f ∘ ray x) 0 ≠ ⊤ := by
  intro h
  have hz : ∀ᶠ t : ℂ in 𝓝[≠] 0, f (ray x t) = 0 :=
    (analyticOrderAt_eq_top.mp h).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hne⟩ := (hz.and (ray_punctured S hx hoff)).exists
  exact hne ht

private theorem add_one_factor {d : ℕ} (S : Finset (Fin d))
    {i : Fin d} (hi : i ∈ S) (k : Fin d → ℕ) (z : E d) :
    (∏ j ∈ S, z j ^ (k j + if j = i then 1 else 0)) =
      z i * (∏ j ∈ S, z j ^ k j) := by
  classical
  rw [show (∏ j ∈ S, z j ^ (k j + if j = i then 1 else 0)) =
      (∏ j ∈ S, z j ^ k j) * ∏ j ∈ S, z j ^ (if j = i then 1 else 0) by
        simp only [pow_add, Finset.prod_mul_distrib]]
  have h : (∏ j ∈ S, z j ^ (if j = i then 1 else 0)) = z i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · exact fun h => (h hi).elim
  rw [h, mul_comm]

/-- A holomorphic germ on a coordinate normal crossing with no zeros off
the crossing is a monomial in its branches times a holomorphic unit. -/
theorem factor {d : ℕ} (S : Finset (Fin d)) {x : E d} {f : E d → ℂ}
    (hx : ∀ i ∈ S, x i = 0) (hf : AnalyticAt ℂ f x)
    (hoff : ∀ᶠ z in 𝓝 x, (∀ i ∈ S, z i ≠ 0) → f z ≠ 0) :
    ∃ (k : Fin d → ℕ) (u : E d → ℂ), AnalyticAt ℂ u x ∧ u x ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, f z = (∏ i ∈ S, z i ^ k i) * u z := by
  generalize hn : analyticOrderNatAt (f ∘ ray x) 0 = n
  induction n generalizing f with
  | zero =>
    have ha : AnalyticAt ℂ (f ∘ ray x) 0 := hf.comp_of_eq (ray_analytic x) (ray_zero x)
    have htop := ray_order_ne_top S hx hoff
    have horder : analyticOrderAt (f ∘ ray x) 0 = 0 := by
      rw [← Nat.cast_analyticOrderNatAt htop, hn, Nat.cast_zero]
    have hunit := ha.analyticOrderAt_eq_zero.mp horder
    refine ⟨fun _ => 0, f, hf, ?_, Eventually.of_forall (fun z => by simp)⟩
    simpa only [Function.comp_apply, ray_zero] using hunit
  | succ n ih =>
    by_cases hunit : f x ≠ 0
    · exact ⟨fun _ => 0, f, hf, hunit, Eventually.of_forall (fun z => by simp)⟩
    obtain ⟨i, hi, hzero⟩ := hyperplane_zero S hx hf (not_ne_iff.mp hunit) hoff
    obtain ⟨g, hg, he⟩ := AnalyticCoordinateDivision.on_coordinate_hyperplane i x (hx i hi) hf hzero
    have hOffG : ∀ᶠ z in 𝓝 x, (∀ j ∈ S, z j ≠ 0) → g z ≠ 0 := by
      filter_upwards [hoff, he] with z hz he hcoord hg0
      exact hz hcoord (by rw [he, hg0, mul_zero])
    have hal := (ray_analytic x).continuousAt.tendsto
    rw [ray_zero] at hal
    have hRay : (f ∘ ray x) =ᶠ[𝓝 0] (id : ℂ → ℂ) * (g ∘ ray x) := by
      filter_upwards [hal.eventually he] with t h
      simpa only [Function.comp_apply, Pi.mul_apply, id_eq, ray, Pi.add_apply, hx i hi,
        zero_add, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using h
    have hOrderG : analyticOrderNatAt (g ∘ ray x) 0 = n := by
      have ha : AnalyticAt ℂ (g ∘ ray x) 0 := hg.comp_of_eq (ray_analytic x) (ray_zero x)
      have htop := ray_order_ne_top S hx hOffG
      have hid : analyticOrderAt (𝕜 := ℂ) id 0 ≠ ⊤ := by simp
      have hm := analyticOrderNatAt_mul analyticAt_id ha hid htop
      have hid₁ : analyticOrderNatAt (𝕜 := ℂ) id 0 = 1 := by simp [analyticOrderNatAt]
      have hcongr := congrArg ENat.toNat (analyticOrderAt_congr hRay)
      change analyticOrderNatAt (f ∘ ray x) 0 = analyticOrderNatAt _ 0 at hcongr
      rw [hn, hm, hid₁] at hcongr
      omega
    obtain ⟨k, u, hu, hunit, hgu⟩ := ih hg hOffG hOrderG
    refine ⟨fun j => k j + if j = i then 1 else 0, u, hu, hunit, ?_⟩
    filter_upwards [he, hgu] with z he hgu
    rw [he, hgu, add_one_factor S hi, mul_assoc]

end CodexAIGC.AnalyticCoordinateFactorization

#print axioms CodexAIGC.AnalyticCoordinateFactorization.factor
