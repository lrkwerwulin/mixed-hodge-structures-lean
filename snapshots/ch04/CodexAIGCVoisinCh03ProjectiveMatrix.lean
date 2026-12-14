import CodexAIGCVoisinCh03ProjectiveCharts
import Mathlib.Tactic.NormNum

/-! A representative-independent rank-one matrix for a projective
point. It separates projective points and supplies a Hausdorff model
for the natural projective atlas. -/
noncomputable section
open scoped BigOperators

namespace CodexAIGC.Voisin.Ch03

def projectiveWeight {m : ℕ} (v : Fin m → ℂ) : ℝ := ∑ j, Complex.normSq (v j)

theorem projectiveWeight_pos {m : ℕ} {v : Fin m → ℂ} (hv : v ≠ 0) : 0 < projectiveWeight v := by
  have hh : ¬∀ j, v j = 0 := by intro h; exact hv (funext h)
  obtain ⟨j,hj⟩ := not_forall.mp hh
  exact Finset.sum_pos' (fun k _ => Complex.normSq_nonneg (v k))
    ⟨j,Finset.mem_univ j,Complex.normSq_pos.mpr hj⟩

theorem projectiveWeight_smul {m : ℕ} (c : ℂ) (v : Fin m → ℂ) :
    projectiveWeight (c • v) = Complex.normSq c * projectiveWeight v := by
  simp only [projectiveWeight,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,Finset.mul_sum]

def rankOneMatrix {m : ℕ} (v : Fin m → ℂ) : Fin m → Fin m → ℂ :=
  fun i j => v i * star (v j) / (projectiveWeight v : ℂ)

theorem rankOneMatrix_smul {m : ℕ} (v : Fin m → ℂ) (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    rankOneMatrix (c • v) = rankOneMatrix v := by
  have hw : (projectiveWeight v : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (projectiveWeight_pos hv)
  have hcs : star c ≠ 0 := star_ne_zero.mpr hc
  ext i j
  simp only [rankOneMatrix,projectiveWeight_smul,Pi.smul_apply,smul_eq_mul,
    star_mul,Complex.ofReal_mul]
  rw [show (Complex.normSq c : ℂ) = c * star c from (Complex.mul_conj c).symm]
  field_simp

theorem rankOneMatrix_diagonal_ne_zero {m : ℕ} (v : Fin m → ℂ) (hv : v ≠ 0) (j : Fin m) :
    rankOneMatrix v j j ≠ 0 ↔ v j ≠ 0 := by
  have hw : (projectiveWeight v : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (projectiveWeight_pos hv)
  constructor
  · intro h hz
    simp only [rankOneMatrix,hz,zero_mul,zero_div,ne_eq,not_true_eq_false] at h
  · intro hj
    exact div_ne_zero (mul_ne_zero hj (star_ne_zero.mpr hj)) hw

theorem rankOneMatrix_column_ratio {m : ℕ} (v : Fin m → ℂ) (hv : v ≠ 0) (i j : Fin m)
    (hj : v j ≠ 0) :
    rankOneMatrix v i j / rankOneMatrix v j j = (v j)⁻¹ * v i := by
  have hw : (projectiveWeight v : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (projectiveWeight_pos hv)
  have hs : star (v j) ≠ 0 := star_ne_zero.mpr hj
  simp only [rankOneMatrix]
  field_simp

def projectiveMatrix {n : ℕ} (p : ComplexProjectiveSpace n) : Fin (n+1) → Fin (n+1) → ℂ :=
  rankOneMatrix p.rep

theorem projectiveMatrix_mk {n : ℕ} (v : Fin (n+1) → ℂ) (hv : v ≠ 0) :
    projectiveMatrix (Projectivization.mk ℂ v hv) = rankOneMatrix v := by
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change rankOneMatrix (Projectivization.mk ℂ v hv).rep = _
  rw [← hc]
  exact rankOneMatrix_smul v hv c.ne_zero

theorem projectiveMatrix_injective {n : ℕ} : Function.Injective (projectiveMatrix (n := n)) := by
  intro p q hpq
  obtain ⟨j,hj⟩ := projectiveChartSource_cover p
  have hjp : p.rep j ≠ 0 := hj
  have hdiag : projectiveMatrix q j j ≠ 0 := by
    rw [← hpq]
    exact (rankOneMatrix_diagonal_ne_zero p.rep p.rep_nonzero j).mpr hjp
  have hjq : q.rep j ≠ 0 := (rankOneMatrix_diagonal_ne_zero q.rep q.rep_nonzero j).mp hdiag
  have hnorm : projectiveNormalize j p = projectiveNormalize j q := by
    ext i
    change (p.rep j)⁻¹ * p.rep i = (q.rep j)⁻¹ * q.rep i
    rw [← rankOneMatrix_column_ratio p.rep p.rep_nonzero i j hjp,
      ← rankOneMatrix_column_ratio q.rep q.rep_nonzero i j hjq]
    change projectiveMatrix p i j / projectiveMatrix p j j =
      projectiveMatrix q i j / projectiveMatrix q j j
    rw [hpq]
  have he : projectiveChartFunction j p = projectiveChartFunction j q := congrArg (j.removeNth) hnorm
  rw [← projectiveChartInverse_function j p hjp,← projectiveChartInverse_function j q hjq,he]

end CodexAIGC.Voisin.Ch03
