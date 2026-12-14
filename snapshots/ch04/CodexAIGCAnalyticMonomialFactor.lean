import CodexAIGCAnalyticHyperplaneZeros
import CodexAIGCAnalyticCoordinateProductDivision
import Mathlib.Analysis.Analytic.Order

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace CodexAIGC.ComplexAnalysis

private abbrev Coord (d : ℕ) := Fin d → ℂ

private theorem analyticAt_line {d : ℕ} {p : Coord d} {f : Coord d → ℂ}
    (hf : AnalyticAt ℂ f p) (v : Coord d) :
    AnalyticAt ℂ (fun w : ℂ => f (p + w • v)) 0 :=
  hf.comp_of_eq (f := fun w : ℂ => p + w • v)
    (analyticAt_const.add (((ContinuousLinearMap.id ℂ ℂ).smulRight v).analyticAt 0))
    (by simp)

private theorem factor_of_line_order {d : ℕ} (S : Finset (Fin d)) (p v : Coord d) (n : ℕ)
    {f : Coord d → ℂ} (hf : AnalyticAt ℂ f p)
    (horder : analyticOrderAt (fun w : ℂ => f (p + w • v)) 0 = (n : ℕ∞))
    (hZ : ∀ᶠ z in 𝓝 p, f z = 0 → ∃ i ∈ S, z i = 0) :
    ∃ I : List (Fin d), (∀ i ∈ I, i ∈ S ∧ p i = 0) ∧
      ∃ q : Coord d → ℂ, AnalyticAt ℂ q p ∧ q p ≠ 0 ∧
        ∀ᶠ z in 𝓝 p, f z = (I.map (fun i => z i)).prod * q z := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hp : f p = 0
    swap
    · exact ⟨[], by simp, f, hf, hp, Eventually.of_forall (fun _ => by simp)⟩
    let L (w : ℂ) := p + w • v
    have hL : Tendsto L (𝓝 0) (𝓝 p) := by
      have hc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
      simpa [L] using (hc.continuousAt (x := (0 : ℂ))).tendsto
    have hline_nonzero : ¬ ∀ᶠ w in 𝓝 0, f (L w) = 0 := by
      intro he
      have htop := analyticOrderAt_eq_top.mpr he
      rw [horder] at htop
      simp at htop
    have hn : ¬ ∀ᶠ z in 𝓝 p, f z = 0 :=
      fun h => hline_nonzero (hL.eventually h)
    obtain ⟨i, hi, hpi, hfi⟩ := exists_hyperplane_of_analytic_zeros S hf hp hn hZ
    obtain ⟨b, hb, hfb⟩ := AnalyticCoordinateProductDivision.divide_one i p hf hfi
    have hbZ : ∀ᶠ z in 𝓝 p, b z = 0 → ∃ j ∈ S, z j = 0 := by
      filter_upwards [hfb, hZ] with z he hz hbz
      exact hz (by rw [he, hbz, mul_zero])
    let l (w : ℂ) := L w i
    have hl (w : ℂ) : l w = w * v i := by
      change (p + w • v) i = _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpi, zero_add]
    have hvi : v i ≠ 0 := by
      intro hv
      apply hline_nonzero
      filter_upwards [hL.eventually hfb] with w hw
      change f (L w) = l w * b (L w) at hw
      rw [hw, hl, hv, mul_zero, zero_mul]
    have hla : AnalyticAt ℂ l 0 := by
      rw [show l = (fun w : ℂ => w * v i) from funext hl]
      exact analyticAt_id.mul analyticAt_const
    have hlo : analyticOrderAt l 0 = 1 := by
      apply (hla.analyticOrderAt_eq_natCast (n := 1)).mpr
      exact ⟨fun _ => v i, analyticAt_const, hvi, Eventually.of_forall (fun w => by
        simpa only [sub_zero, pow_one, smul_eq_mul] using hl w)⟩
    have hba : AnalyticAt ℂ (fun w => b (L w)) 0 := analyticAt_line hb v
    have hEq : (n : ℕ∞) = 1 + analyticOrderAt (fun w => b (L w)) 0 := by
      calc
        (n : ℕ∞) = analyticOrderAt (fun w => f (L w)) 0 := horder.symm
        _ = analyticOrderAt (l * (fun w => b (L w))) 0 := analyticOrderAt_congr (hL.eventually hfb)
        _ = _ := by rw [analyticOrderAt_mul hla hba, hlo]
    have hfin : analyticOrderAt (fun w => b (L w)) 0 ≠ ⊤ := by
      intro ht
      simp [ht] at hEq
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
    have hnm : n = 1 + m := by
      rw [← hm] at hEq
      exact_mod_cast hEq
    have hmlt : m < n := by omega
    obtain ⟨I, hI, q, hq, hqp, hqb⟩ := ih m hmlt hb hm.symm hbZ
    refine ⟨i :: I, ?_, q, hq, hqp, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨hi, hpi⟩
      · exact hI j hj
    · filter_upwards [hfb, hqb] with z hz hzb
      rw [hz, hzb, List.map_cons, List.prod_cons, mul_assoc]

/-- A holomorphic germ whose zeros lie in a union of coordinate hyperplanes
is a product of their coordinate functions, with repetition, times a unit. -/
theorem exists_monomial_factor_of_zeros {d : ℕ} (S : Finset (Fin d))
    {p : Coord d} {f : Coord d → ℂ} (hf : AnalyticAt ℂ f p)
    (hn : ¬ ∀ᶠ z in 𝓝 p, f z = 0)
    (hZ : ∀ᶠ z in 𝓝 p, f z = 0 → ∃ i ∈ S, z i = 0) :
    ∃ I : List (Fin d), (∀ i ∈ I, i ∈ S ∧ p i = 0) ∧
      ∃ q : Coord d → ℂ, AnalyticAt ℂ q p ∧ q p ≠ 0 ∧
        ∀ᶠ z in 𝓝 p, f z = (I.map (fun i => z i)).prod * q z := by
  by_cases hp : f p = 0
  swap
  · exact ⟨[], by simp, f, hf, hp, Eventually.of_forall (fun _ => by simp)⟩
  obtain ⟨v, _, hv⟩ := exists_line_of_analytic_zero_not_eventually_zero hf hp hn
  have hfin : analyticOrderAt (fun w : ℂ => f (p + w • v)) 0 ≠ ⊤ :=
    fun ht => hv (analyticOrderAt_eq_top.mp ht)
  obtain ⟨n, hn'⟩ := ENat.ne_top_iff_exists.mp hfin
  exact factor_of_line_order S p v n hf hn'.symm hZ

#print axioms exists_monomial_factor_of_zeros

end CodexAIGC.ComplexAnalysis
