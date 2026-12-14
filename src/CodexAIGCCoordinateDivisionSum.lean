import CodexAIGCCoordinateDivisionRadius
import CodexAIGCCoordinateDivisionTelescoping

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators NNReal ENNReal Topology
open Filter
namespace CodexAIGC.CoordinateDivisionSum
open CoordinateDivisionCoefficients CoordinateDivisionRadius CoordinateDivisionTelescoping
variable {d : ℕ} (i : Fin d)

theorem project_norm_apply (z : E d) : ‖project i z‖ ≤ ‖z‖ := by
  calc
    ‖project i z‖ ≤ ‖project i‖ * ‖z‖ := (project i).le_opNorm z
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (project_norm i) (norm_nonneg z)
    _ = ‖z‖ := one_mul _

theorem project_mem_eball {r : ℝ≥0∞} (z : E d) (hz : z ∈ Metric.eball (0 : E d) r) :
    project i z ∈ Metric.eball (0 : E d) r := by
  rw [mem_eball_zero_iff] at hz ⊢
  have hn : ‖project i z‖₊ ≤ ‖z‖₊ := by exact_mod_cast project_norm_apply i z
  exact (ENNReal.coe_le_coe.mpr hn).trans_lt hz

theorem sum_difference (p : FormalMultilinearSeries ℂ (E d) ℂ) (z : E d)
    (hz : z ∈ Metric.eball (0 : E d) p.radius) :
    p.sum z - p.sum (project i z) = z i * (series i p).sum z := by
  have hp : HasSum (fun n : ℕ => p n (fun _ => z) - p n (fun _ => project i z))
      (p.sum z - p.sum (project i z)) :=
    (p.hasSum hz).sub (p.hasSum (project_mem_eball i z hz))
  have hzero : p 0 (fun _ => z) - p 0 (fun _ => project i z) = 0 := by
    have h : (fun _ : Fin 0 => z) = (fun _ : Fin 0 => project i z) :=
      funext (fun k => Fin.elim0 k)
    rw [h,sub_self]
  have htail : HasSum (fun n => p (n+1) (fun _ => z) - p (n+1) (fun _ => project i z))
      (p.sum z - p.sum (project i z)) := by
    exact (hasSum_nat_add_iff
      (f := fun n : ℕ => p n (fun _ => z) - p n (fun _ => project i z))
      (g := p.sum z - p.sum (project i z)) 1).2 (by
        simpa only [Finset.sum_range_one,hzero,add_zero] using hp)
  have hqz : z ∈ Metric.eball (0 : E d) (series i p).radius := by
    rw [mem_eball_zero_iff] at hz ⊢
    exact hz.trans_le (radius_le i p)
  have hq := ((series i p).hasSum hqz).mul_left (z i)
  apply htail.unique
  have he : (fun n : ℕ => p (n+1) (fun _ => z) - p (n+1) (fun _ => project i z)) =
      (fun n : ℕ => z i * series i p n (fun _ => z)) := by
    funext n
    exact diagonal_difference i n (p (n+1)) z
  rw [he]
  exact hq

theorem analytic (p : FormalMultilinearSeries ℂ (E d) ℂ) :
    AnalyticOnNhd ℂ (series i p).sum (Metric.eball (0 : E d) p.radius) := by
  intro z hz
  apply (series i p).analyticOnNhd
  rw [mem_eball_zero_iff] at hz ⊢
  exact hz.trans_le (radius_le i p)

end CodexAIGC.CoordinateDivisionSum
