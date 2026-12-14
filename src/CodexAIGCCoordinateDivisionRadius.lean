import CodexAIGCCoordinateDivisionCoefficients
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators NNReal ENNReal
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.CoordinateDivisionRadius
open CoordinateDivisionCoefficients
variable {d : ℕ} (i : Fin d)

theorem almost_full_card (n : ℕ) :
    Fintype.card {s : Finset (Fin (1+n)) // s.card = n} = 1+n := by
  calc
    Fintype.card {s : Finset (Fin (1+n)) // s.card = n} =
        ((Finset.univ : Finset (Fin (1+n))).powersetCard n).card :=
      Fintype.card_of_subtype _ (fun s => by simp)
    _ = 1+n := by
      rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
      simpa only [Nat.add_comm 1 n] using Nat.choose_succ_self_right n

theorem weighted_summable (p : FormalMultilinearSeries ℂ (E d) ℂ) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < p.radius) :
    Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ) * ‖p (n+1)‖ * (r : ℝ)^n) := by
  have hs := (NNReal.summable_sigma.1 (p.changeOriginSeries_summable_aux₂ hr 1)).2
  have hc (n : ℕ) : (∑' (_s : {s : Finset (Fin (1+n)) // s.card = n}), ‖p (1+n)‖₊ * r^n) =
      ((1+n : ℕ) : ℝ≥0) * (‖p (1+n)‖₊ * r^n) := by
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,almost_full_card,nsmul_eq_mul]
  simp only [hc] at hs
  have hn (n : ℕ) : ‖p (1+n)‖₊ = ‖p (n+1)‖₊ :=
    congrArg (fun k : ℕ => ‖p k‖₊) (Nat.add_comm 1 n)
  have hs' : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ≥0) * ‖p (n+1)‖₊ * r^n) := by
    simpa only [hn,Nat.add_comm 1,mul_assoc] using hs
  have hreal := NNReal.summable_coe.2 hs'
  simpa only [NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,coe_nnnorm] using hreal

def series (p : FormalMultilinearSeries ℂ (E d) ℂ) : FormalMultilinearSeries ℂ (E d) ℂ :=
  fun n => coefficient i n (p (n+1))

theorem radius_at_least (p : FormalMultilinearSeries ℂ (E d) ℂ) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < p.radius) : (r : ℝ≥0∞) ≤ (series i p).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable
  apply Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => mul_le_mul_of_nonneg_right (coefficient_norm i n (p (n+1))) (by positivity))
    (weighted_summable p hr)

theorem radius_le (p : FormalMultilinearSeries ℂ (E d) ℂ) : p.radius ≤ (series i p).radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  exact radius_at_least i p hr

theorem radius_pos (p : FormalMultilinearSeries ℂ (E d) ℂ) (hp : 0 < p.radius) :
    0 < (series i p).radius := hp.trans_le (radius_le i p)

end CodexAIGC.CoordinateDivisionRadius
