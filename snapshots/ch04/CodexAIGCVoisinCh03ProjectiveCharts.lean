import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The actual complex projective quotient and its affine charts.
This supplies the projective-space dependency of §3.3; all normalization
formulas are independent of the representative of a projective point. -/
noncomputable section
open Set

namespace CodexAIGC.Voisin.Ch03

abbrev ComplexProjectiveSpace (n : ℕ) := Projectivization ℂ (Fin (n+1) → ℂ)

def normalizeVector {n : ℕ} (i : Fin (n+1)) (v : Fin (n+1) → ℂ) : Fin (n+1) → ℂ :=
  fun j => (v i)⁻¹ * v j

theorem normalizeVector_smul {n : ℕ} (i : Fin (n+1)) (v : Fin (n+1) → ℂ)
    {c : ℂ} (hc : c ≠ 0) : normalizeVector i (c • v) = normalizeVector i v := by
  ext j
  by_cases hi : v i = 0
  · simp [normalizeVector,hi]
  · simp only [normalizeVector,Pi.smul_apply,smul_eq_mul]
    field_simp

def projectiveNormalize {n : ℕ} (i : Fin (n+1)) (p : ComplexProjectiveSpace n) : Fin (n+1) → ℂ :=
  normalizeVector i p.rep

theorem projectiveNormalize_mk {n : ℕ} (i : Fin (n+1)) (v : Fin (n+1) → ℂ) (hv : v ≠ 0) :
    projectiveNormalize i (Projectivization.mk ℂ v hv) = normalizeVector i v := by
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change normalizeVector i (Projectivization.mk ℂ v hv).rep = _
  rw [← hc]
  exact normalizeVector_smul i v c.ne_zero

def projectiveChartSource {n : ℕ} (i : Fin (n+1)) : Set (ComplexProjectiveSpace n) :=
  {p | p.rep i ≠ 0}

theorem projectiveChartSource_iff {n : ℕ} (i : Fin (n+1)) (p : ComplexProjectiveSpace n) :
    p ∈ projectiveChartSource i ↔ projectiveNormalize i p i = 1 := by
  change p.rep i ≠ 0 ↔ (p.rep i)⁻¹ * p.rep i = 1
  constructor
  · exact inv_mul_cancel₀
  · intro h hz
    simpa only [hz,inv_zero,mul_zero,zero_ne_one] using h

theorem projectiveChartSource_mk {n : ℕ} (i : Fin (n+1)) (v : Fin (n+1) → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ projectiveChartSource i ↔ v i ≠ 0 := by
  rw [projectiveChartSource_iff,projectiveNormalize_mk]
  change (v i)⁻¹ * v i = 1 ↔ v i ≠ 0
  constructor
  · intro h hz
    simpa only [hz,inv_zero,mul_zero,zero_ne_one] using h
  · exact inv_mul_cancel₀

theorem projectiveChartSource_cover {n : ℕ} (p : ComplexProjectiveSpace n) :
    ∃ i, p ∈ projectiveChartSource i := by
  by_contra h
  apply p.rep_nonzero
  ext i
  exact not_ne_iff.mp (fun hi => h ⟨i,hi⟩)

def affineProjectiveVector {n : ℕ} (i : Fin (n+1)) (z : Fin n → ℂ) : Fin (n+1) → ℂ :=
  i.insertNth 1 z

@[simp] theorem affineProjectiveVector_coordinate {n : ℕ} (i : Fin (n+1)) (z : Fin n → ℂ) :
    affineProjectiveVector i z i = 1 := Fin.insertNth_apply_same _ _ _

theorem affineProjectiveVector_ne_zero {n : ℕ} (i : Fin (n+1)) (z : Fin n → ℂ) :
    affineProjectiveVector i z ≠ 0 := by
  intro h
  have hi := congrArg (fun v : Fin (n+1) → ℂ => v i) h
  simpa using hi

def projectiveChartInverse {n : ℕ} (i : Fin (n+1)) (z : Fin n → ℂ) : ComplexProjectiveSpace n :=
  Projectivization.mk ℂ (affineProjectiveVector i z) (affineProjectiveVector_ne_zero i z)

def projectiveChartFunction {n : ℕ} (i : Fin (n+1)) (p : ComplexProjectiveSpace n) : Fin n → ℂ :=
  i.removeNth (projectiveNormalize i p)

@[simp] theorem projectiveChartInverse_mem {n : ℕ} (i : Fin (n+1)) (z : Fin n → ℂ) :
    projectiveChartInverse i z ∈ projectiveChartSource i := by
  rw [projectiveChartInverse,projectiveChartSource_mk]
  simp

@[simp] theorem projectiveChartFunction_inverse {n : ℕ} (i : Fin (n+1)) (z : Fin n → ℂ) :
    projectiveChartFunction i (projectiveChartInverse i z) = z := by
  ext k
  change projectiveNormalize i (projectiveChartInverse i z) (i.succAbove k) = z k
  rw [projectiveChartInverse,projectiveNormalize_mk]
  simp [normalizeVector,affineProjectiveVector]

theorem projectiveChartInverse_function {n : ℕ} (i : Fin (n+1)) (p : ComplexProjectiveSpace n)
    (hp : p ∈ projectiveChartSource i) :
    projectiveChartInverse i (projectiveChartFunction i p) = p := by
  have hnorm : projectiveNormalize i p i = 1 := (projectiveChartSource_iff i p).mp hp
  have hvec : affineProjectiveVector i (projectiveChartFunction i p) = projectiveNormalize i p := by
    simp only [affineProjectiveVector,projectiveChartFunction,Fin.insertNth_removeNth]
    exact Function.update_eq_self_iff.mpr hnorm.symm
  unfold projectiveChartInverse
  apply (Projectivization.mk_eq_mk_iff' ℂ _ p.rep _ p.rep_nonzero).mpr
    ⟨(p.rep i)⁻¹,?_⟩ |>.trans p.mk_rep
  rw [hvec]
  rfl

def projectiveChart {n : ℕ} (i : Fin (n+1)) : PartialEquiv (ComplexProjectiveSpace n) (Fin n → ℂ) where
  toFun := projectiveChartFunction i
  invFun := projectiveChartInverse i
  source := projectiveChartSource i
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := projectiveChartInverse_mem i _
  left_inv' := projectiveChartInverse_function i
  right_inv' _ _ := projectiveChartFunction_inverse i _

theorem projective_transition_source {n : ℕ} (i j : Fin (n+1)) :
    ((projectiveChart i).symm.trans (projectiveChart j)).source =
      {z | affineProjectiveVector i z j ≠ 0} := by
  ext z
  change (z ∈ univ ∧ projectiveChartInverse i z ∈ projectiveChartSource j) ↔ _
  simp only [mem_univ,true_and,projectiveChartInverse,projectiveChartSource_mk,mem_setOf_eq]

theorem projective_transition_apply {n : ℕ} (i j : Fin (n+1)) (z : Fin n → ℂ) (k : Fin n) :
    ((projectiveChart i).symm.trans (projectiveChart j)) z k =
      (affineProjectiveVector i z j)⁻¹ * affineProjectiveVector i z (j.succAbove k) := by
  change projectiveChartFunction j (projectiveChartInverse i z) k = _
  simp only [projectiveChartFunction,projectiveChartInverse,projectiveNormalize_mk,
    Fin.removeNth,normalizeVector]

end CodexAIGC.Voisin.Ch03
