import CodexAIGCVoisinCh03FubiniStudyPotential
import CodexAIGCVoisinCh03FubiniStudyChart
import Mathlib.Tactic.FinCases

/-! The genuine normalized Fubini–Study two-form in the standard
projective coordinate model, with smoothness, closedness, positivity,
type (1,1), and proved pullback compatibility on every overlap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open ContinuousAlternatingMap
open scoped ContDiff

namespace CodexAIGC.Voisin.Ch03
open CodexAIGC.Voisin.Ch02

def coordinateFubiniStudy {n : ℕ} (z : Fin n → ℂ) :
    (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (-(4*Real.pi)⁻¹ : ℝ) • ComplexPotentials.ddcForm affineProjectivePotential z

theorem coordinateFubiniStudy_contDiff {n : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateFubiniStudy (n := n)) := by
  have hdc := ComplexPotentials.contDiff_dcForm (affineProjectivePotential_contDiff (n := n))
  have hfd := hdc.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact ((alternatizeUncurryFinCLM ℝ (Fin n → ℂ) ℝ).contDiff.comp hfd).const_smul
    (-(4*Real.pi)⁻¹ : ℝ)

theorem coordinateFubiniStudy_closed {n : ℕ} :
    extDeriv (coordinateFubiniStudy (n := n)) = 0 := by
  funext z
  change extDeriv ((-(4*Real.pi)⁻¹ : ℝ) •
    (ComplexPotentials.ddcForm (affineProjectivePotential (n := n)))) z = 0
  rw [extDeriv_fun_smul]
  rw [congrFun (ComplexPotentials.extDeriv_ddcForm affineProjectivePotential_contDiff) z]
  simp only [Pi.zero_apply,smul_zero]

theorem coordinateFubiniStudy_compatible {n : ℕ} (i j : Fin (n+1)) {z : Fin n → ℂ}
    (hz : affineProjectiveVector i z j ≠ 0) :
    (coordinateFubiniStudy (projectiveTransition i j z)).compContinuousLinearMap
        (fderiv ℝ (projectiveTransition i j) z) = coordinateFubiniStudy z := by
  have h := congrArg (fun A : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ => (-(4*Real.pi)⁻¹ : ℝ) • A)
    (projective_ddc_potential_compatible i j hz)
  ext v
  exact congrArg (fun A : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ => A v) h

theorem coordinateFubiniStudy_eq_euclidean {n : ℕ} (z : Fin n → ℂ) :
    coordinateFubiniStudy z =
      (fubiniStudyChartForm ((EuclideanSpace.equiv (Fin n) ℂ).symm z)).compContinuousLinearMap
        (((EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap).restrictScalars ℝ) := by
  have heq : (affineProjectivePotential (n := n)) =
      Kahler.fsPotential ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm :=
    funext affineProjectivePotential_eq_fs
  have hn := ComplexPotentials.ddcForm_comp
    (Kahler.contDiff_fsPotential (E := EuclideanSpace ℂ (Fin n)))
    ((EuclideanSpace.equiv (Fin n) ℂ).symm.contDiff (n := ω)).contDiffAt (x := z)
  rw [← heq] at hn
  have hd : fderiv ℝ (fun w : Fin n → ℂ => (EuclideanSpace.equiv (Fin n) ℂ).symm w) z =
      (((EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap).restrictScalars ℝ) :=
    (((EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap).restrictScalars ℝ).hasFDerivAt.fderiv
  rw [hd] at hn
  change (-(4*Real.pi)⁻¹ : ℝ) • ComplexPotentials.ddcForm affineProjectivePotential z = _
  rw [hn]
  rfl

theorem coordinateFubiniStudy_positive {n : ℕ} (z : Fin n → ℂ) {v : Fin n → ℂ}
    (hv : v ≠ 0) : 0 < coordinateFubiniStudy z ![v,Complex.I • v] := by
  rw [coordinateFubiniStudy_eq_euclidean]
  have hh : (EuclideanSpace.equiv (Fin n) ℂ).symm v ≠ 0 :=
    fun h => hv ((EuclideanSpace.equiv (Fin n) ℂ).symm.injective
      (h.trans ((EuclideanSpace.equiv (Fin n) ℂ).symm.map_zero).symm))
  have hpair : (fun i : Fin 2 => (EuclideanSpace.equiv (Fin n) ℂ).symm (![v,Complex.I • v] i)) =
      ![(EuclideanSpace.equiv (Fin n) ℂ).symm v,Complex.I • (EuclideanSpace.equiv (Fin n) ℂ).symm v] := by
    funext i
    fin_cases i <;> simp
  change 0 < fubiniStudyChartForm ((EuclideanSpace.equiv (Fin n) ℂ).symm z)
    (fun i => (EuclideanSpace.equiv (Fin n) ℂ).symm (![v,Complex.I • v] i))
  rw [hpair]
  exact fubiniStudyChart_positive _ hh

theorem coordinateFubiniStudy_i_invariant {n : ℕ} (z u v : Fin n → ℂ) :
    coordinateFubiniStudy z ![Complex.I • u,Complex.I • v] = coordinateFubiniStudy z ![u,v] := by
  rw [coordinateFubiniStudy_eq_euclidean]
  have hpair (a b : Fin n → ℂ) :
      (fun i : Fin 2 => (EuclideanSpace.equiv (Fin n) ℂ).symm (![a,b] i)) =
        ![(EuclideanSpace.equiv (Fin n) ℂ).symm a,(EuclideanSpace.equiv (Fin n) ℂ).symm b] := by
    funext i
    fin_cases i <;> rfl
  change fubiniStudyChartForm ((EuclideanSpace.equiv (Fin n) ℂ).symm z)
    (fun i => (EuclideanSpace.equiv (Fin n) ℂ).symm (![Complex.I • u,Complex.I • v] i)) =
    fubiniStudyChartForm ((EuclideanSpace.equiv (Fin n) ℂ).symm z)
    (fun i => (EuclideanSpace.equiv (Fin n) ℂ).symm (![u,v] i))
  rw [hpair,hpair,map_smul,map_smul]
  exact fubiniStudyChart_i_invariant _ _ _

end CodexAIGC.Voisin.Ch03
