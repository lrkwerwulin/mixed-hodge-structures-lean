import CodexAIGCVoisinCh03TautologicalCore
import CodexAIGCVoisinCh03ProjectiveMatrix
import CodexAIGCVoisinCh02Pluriharmonic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The actual Fubini–Study chart potentials in the standard projective
coordinates. Their difference on an overlap is twice the logarithm of
the nonvanishing holomorphic transition function. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter ContinuousAlternatingMap
open scoped ContDiff Topology

namespace CodexAIGC.Voisin.Ch03
open CodexAIGC.Voisin.Ch02

theorem projectiveWeight_nonneg {m : ℕ} (v : Fin m → ℂ) : 0 ≤ projectiveWeight v :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem projectiveWeight_affine {n : ℕ} (i : Fin (n+1)) (z : Fin n → ℂ) :
    projectiveWeight (affineProjectiveVector i z) = 1 + projectiveWeight z := by
  unfold projectiveWeight
  rw [Fin.sum_univ_succAbove _ i]
  simp [affineProjectiveVector]

def affineProjectivePotential {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  Real.log (1+projectiveWeight z)

theorem affineProjectivePotential_eq_fs {n : ℕ} (z : Fin n → ℂ) :
    affineProjectivePotential z =
      Kahler.fsPotential ((EuclideanSpace.equiv (Fin n) ℂ).symm z) := by
  simp only [affineProjectivePotential,Kahler.fsPotential,EuclideanSpace.norm_sq_eq,
    projectiveWeight,Complex.normSq_eq_norm_sq]
  rfl

theorem affineProjectivePotential_contDiff {n : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (affineProjectivePotential (n := n)) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin n → ℂ =>
      Kahler.fsPotential ((EuclideanSpace.equiv (Fin n) ℂ).symm z)) :=
    (Kahler.contDiff_fsPotential (E := EuclideanSpace ℂ (Fin n))).comp
      (((EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap).restrictScalars ℝ).contDiff
  rw [show (affineProjectivePotential (n := n)) =
    (fun z => Kahler.fsPotential ((EuclideanSpace.equiv (Fin n) ℂ).symm z)) from
      funext affineProjectivePotential_eq_fs]
  exact h

abbrev projectiveTransition {n : ℕ} (i j : Fin (n+1)) (z : Fin n → ℂ) : Fin n → ℂ :=
  projectiveChartFunction j (projectiveChartInverse i z)

theorem affine_projectiveTransition {n : ℕ} (i j : Fin (n+1)) (z : Fin n → ℂ)
    (hz : affineProjectiveVector i z j ≠ 0) :
    affineProjectiveVector j (projectiveTransition i j z) =
      (affineProjectiveVector i z j)⁻¹ • affineProjectiveVector i z := by
  have h := projectiveNormalize_eq_affine j (projectiveChartInverse i z)
    ((projectiveChartSource_mk j _ (affineProjectiveVector_ne_zero i z)).mpr hz)
  rw [projectiveChartInverse,projectiveNormalize_mk] at h
  exact h.symm

theorem projective_transition_potential {n : ℕ} (i j : Fin (n+1)) (z : Fin n → ℂ)
    (hz : affineProjectiveVector i z j ≠ 0) :
    affineProjectivePotential (projectiveTransition i j z) =
      affineProjectivePotential z - 2*Real.log ‖affineProjectiveVector i z j‖ := by
  have hw : 1+projectiveWeight (projectiveTransition i j z) =
      (1+projectiveWeight z) / Complex.normSq (affineProjectiveVector i z j) := by
    rw [← projectiveWeight_affine j,affine_projectiveTransition i j z hz,
      projectiveWeight_smul,projectiveWeight_affine]
    simp [div_eq_mul_inv,mul_comm]
  unfold affineProjectivePotential
  have hp : 0 < 1+projectiveWeight z := by linarith [projectiveWeight_nonneg z]
  rw [hw,Real.log_div hp.ne' (Complex.normSq_pos.mpr hz).ne',
    Complex.normSq_eq_norm_sq,Real.log_pow]
  norm_num

theorem projectiveTransition_contDiffAt {n : ℕ} (i j : Fin (n+1)) {z : Fin n → ℂ}
    (hz : affineProjectiveVector i z j ≠ 0) :
    ContDiffAt ℂ ⊤ (projectiveTransition i j) z := by
  have ha : ContDiff ℂ ω (affineProjectiveVector (n := n) i) := by
    apply contDiff_pi.mpr
    intro k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l,rfl⟩
    · simpa only [affineProjectiveVector_coordinate] using
        (contDiff_const : ContDiff ℂ ω (fun _ : Fin n → ℂ => (1 : ℂ)))
    · simpa only [affineProjectiveVector,Fin.insertNth_apply_succAbove] using
        (contDiff_apply ℂ ℂ l : ContDiff ℂ ω (fun w : Fin n → ℂ => w l))
  apply contDiffAt_pi.mpr
  intro k
  have hd := ((contDiff_apply ℂ ℂ j).comp ha).contDiffAt (x := z)
  have hn := ((contDiff_apply ℂ ℂ (j.succAbove k)).comp ha).contDiffAt (x := z)
  exact (hd.inv hz |>.mul hn).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun w => projective_transition_apply i j w k))

theorem transition_log_norm_pluriharmonic {n : ℕ} (i j : Fin (n+1)) {z : Fin n → ℂ}
    (hz : affineProjectiveVector i z j ≠ 0) :
    ComplexPotentials.ddcForm (fun w => Real.log ‖affineProjectiveVector i w j‖) z = 0 := by
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
  · simp only [affineProjectiveVector_coordinate,norm_one,Real.log_one]
    have hc : ComplexPotentials.dcForm (fun _ : Fin n → ℂ => (0 : ℝ)) = fun _ => 0 := by
      funext w
      ext v
      simp [ComplexPotentials.dcForm_apply]
    rw [ComplexPotentials.ddcForm,hc]
    ext v
    simp [extDeriv,alternatizeUncurryFin_apply]
  · simpa only [affineProjectiveVector,Fin.insertNth_apply_succAbove,ContinuousLinearMap.proj_apply] using
      (ComplexPotentials.ddcForm_log_norm_eq_zero
        (ContinuousLinearMap.proj k : (Fin n → ℂ) →L[ℂ] ℂ)
        (by simpa only [affineProjectiveVector,Fin.insertNth_apply_succAbove,
          ContinuousLinearMap.proj_apply] using hz))

theorem ddcForm_congr_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K L : E → ℝ} {x : E} (h : K =ᶠ[𝓝 x] L) :
    ComplexPotentials.ddcForm K x = ComplexPotentials.ddcForm L x := by
  apply Filter.EventuallyEq.extDeriv_eq
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  simp only [ComplexPotentials.dcForm,hy]

theorem projective_ddc_potential_compatible {n : ℕ} (i j : Fin (n+1)) {z : Fin n → ℂ}
    (hz : affineProjectiveVector i z j ≠ 0) :
    (ComplexPotentials.ddcForm affineProjectivePotential (projectiveTransition i j z)).compContinuousLinearMap
        (fderiv ℝ (projectiveTransition i j) z) =
      ComplexPotentials.ddcForm affineProjectivePotential z := by
  rw [← ComplexPotentials.ddcForm_comp affineProjectivePotential_contDiff
    (projectiveTransition_contDiffAt i j hz)]
  have hopen : IsOpen {w : Fin n → ℂ | affineProjectiveVector i w j ≠ 0} := by
    rw [← projective_transition_source]
    exact projective_transition_isOpen i j
  have heq : affineProjectivePotential ∘ projectiveTransition i j =ᶠ[𝓝 z]
      affineProjectivePotential - (2 : ℝ) • (fun w => Real.log ‖affineProjectiveVector i w j‖) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact projective_transition_potential i j w hw
  rw [ddcForm_congr_nhds heq]
  have hden : ContDiffAt ℝ (2 : WithTop ℕ∞)
      (fun w : Fin n → ℂ => Real.log ‖affineProjectiveVector i w j‖) z := by
    have hc : ContDiffAt ℝ (2 : WithTop ℕ∞)
        (fun w : Fin n → ℂ => affineProjectiveVector i w j) z :=
      (((contDiff_apply ℂ ℂ j).comp (affineProjectiveVector_contDiff i)).contDiffAt
        |>.restrict_scalars ℝ).of_le (by decide)
    exact (hc.norm ℂ hz).log (norm_ne_zero_iff.mpr hz)
  rw [ComplexPotentials.ddcForm_sub' (K₂ := (2 : ℝ) • (fun w => Real.log ‖affineProjectiveVector i w j‖))
    (affineProjectivePotential_contDiff.contDiffAt.of_le (by decide))
    (hden.const_smul (2 : ℝ)),ComplexPotentials.ddcForm_const_smul' 2 hden,
    transition_log_norm_pluriharmonic i j hz,smul_zero,sub_zero]

end CodexAIGC.Voisin.Ch03
