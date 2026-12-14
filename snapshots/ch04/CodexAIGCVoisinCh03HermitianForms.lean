import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The complete algebraic correspondence of Lemma 3.3, without a
positivity or nondegeneracy assumption. The convention is complex linear
in the first variable. The type-(1,1) condition is initially expressed by
invariance under simultaneous multiplication by i; its comparison with
the genuine complexified eigenspaces is proved separately. -/
noncomputable section
open Complex

namespace CodexAIGC.Voisin.Ch03

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
  [IsScalarTower ℝ ℂ V]

structure HermitianForm (V : Type*) [AddCommGroup V] [Module ℂ V] where
  sesq : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ
  symmetry : ∀ u v, sesq u v = star (sesq v u)

@[ext] theorem HermitianForm.ext {h k : HermitianForm V}
    (e : ∀ u v, h.sesq u v = k.sesq u v) : h = k := by
  cases h; cases k
  congr 1
  exact LinearMap.ext₂ e

structure RealOneOneForm (V : Type*) [AddCommGroup V] [Module ℂ V] [Module ℝ V] where
  form : LinearMap.BilinForm ℝ V
  skew : ∀ u v, form u v = -form v u
  invariant : ∀ u v, form (Complex.I • u) (Complex.I • v) = form u v

@[ext] theorem RealOneOneForm.ext {a b : RealOneOneForm V}
    (e : ∀ u v, a.form u v = b.form u v) : a = b := by
  cases a; cases b
  congr 1
  exact LinearMap.ext₂ e

theorem HermitianForm.real_smul_left (h : HermitianForm V) (r : ℝ) (u v : V) :
    h.sesq (r • u) v = r • h.sesq u v := by
  rw [← IsScalarTower.algebraMap_smul ℂ r u, LinearMap.map_smulₛₗ₂]
  simp

theorem HermitianForm.real_smul_right (h : HermitianForm V) (r : ℝ) (u v : V) :
    h.sesq u (r • v) = r • h.sesq u v := by
  rw [← IsScalarTower.algebraMap_smul ℂ r v, map_smulₛₗ]
  simp

def HermitianForm.realPart (h : HermitianForm V) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun u v => (h.sesq u v).re)
    (by intros; simp [LinearMap.map_add₂])
    (by intros; rw [h.real_smul_left]; simp)
    (by intros; simp)
    (by intros; rw [h.real_smul_right]; simp)

def HermitianForm.negativeImaginaryPart (h : HermitianForm V) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun u v => -(h.sesq u v).im)
    (by intros; simp [LinearMap.map_add₂]; ring)
    (by intros; rw [h.real_smul_left]; simp [mul_neg])
    (by intros; simp; ring)
    (by intros; rw [h.real_smul_right]; simp [mul_neg])

def HermitianForm.toRealOneOne (h : HermitianForm V) : RealOneOneForm V where
  form := h.negativeImaginaryPart
  skew u v := by
    change -(h.sesq u v).im = -(-(h.sesq v u).im)
    rw [h.symmetry u v]
    simp
  invariant u v := by
    change -(h.sesq (I • u) (I • v)).im = -(h.sesq u v).im
    simp [LinearMap.map_smulₛₗ₂, map_smulₛₗ, smul_smul]

theorem RealOneOneForm.diagonal (a : RealOneOneForm V) (v : V) : a.form v v = 0 := by
  have h := a.skew v v
  linarith

theorem RealOneOneForm.mixed (a : RealOneOneForm V) (u v : V) :
    a.form (I • u) v = -a.form u (I • v) := by
  have h := a.invariant u (I • v)
  have hh : -a.form (I • u) v = a.form u (I • v) := by
    simpa [smul_smul] using h
  linarith

theorem RealOneOneForm.metric_symmetry (a : RealOneOneForm V) (u v : V) :
    a.form u (I • v) = a.form v (I • u) := by
  rw [a.skew u (I • v), a.mixed v u, neg_neg]

def RealOneOneForm.metric (a : RealOneOneForm V) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun u v => a.form u (I • v))
    (by intros; exact a.form.map_add₂ _ _ _)
    (by intros; exact a.form.map_smul₂ _ _ _)
    (by intros; simp [smul_add])
    (by intros; rw [smul_comm I]; exact (a.form _).map_smul _ _)

def RealOneOneForm.hermitianValue (a : RealOneOneForm V) (u v : V) : ℂ :=
  ⟨a.form u (I • v), -a.form u v⟩

theorem RealOneOneForm.hermitianValue_I_left (a : RealOneOneForm V) (u v : V) :
    a.hermitianValue (I • u) v = I * a.hermitianValue u v := by
  apply Complex.ext <;>
    simp [RealOneOneForm.hermitianValue, a.invariant, a.mixed]

theorem RealOneOneForm.hermitianValue_I_right (a : RealOneOneForm V) (u v : V) :
    a.hermitianValue u (I • v) = -I * a.hermitianValue u v := by
  apply Complex.ext <;>
    simp [RealOneOneForm.hermitianValue, smul_smul]

theorem complex_smul_real_decomposition (c : ℂ) (u : V) :
    c • u = c.re • u + c.im • (I • u) := by
  rw [← IsScalarTower.algebraMap_smul ℂ c.re u,
    ← IsScalarTower.algebraMap_smul ℂ c.im (I • u), smul_smul, ← add_smul]
  congr 1
  apply Complex.ext <;> simp

def RealOneOneForm.toHermitian (a : RealOneOneForm V) : HermitianForm V where
  sesq := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) a.hermitianValue
    (by intros; apply Complex.ext <;>
      simp [RealOneOneForm.hermitianValue, LinearMap.map_add₂]; ring)
    (by
      intro c u v
      rw [complex_smul_real_decomposition c u]
      change a.hermitianValue (c.re • u + c.im • (I • u)) v = c * a.hermitianValue u v
      apply Complex.ext <;>
        simp [RealOneOneForm.hermitianValue, LinearMap.map_add₂,
          LinearMap.map_smul₂, a.mixed, a.invariant, smul_smul] <;> ring)
    (by intros; apply Complex.ext <;>
      simp [RealOneOneForm.hermitianValue, smul_add]; ring)
    (by
      intro c u v
      rw [complex_smul_real_decomposition c v]
      change a.hermitianValue u (c.re • v + c.im • (I • v)) = star c * a.hermitianValue u v
      apply Complex.ext <;>
        simp [RealOneOneForm.hermitianValue, smul_add, smul_comm I, smul_smul] <;> ring)
  symmetry u v := by
    apply Complex.ext
    · exact a.metric_symmetry u v
    · change -a.form u v = -(-a.form v u)
      rw [a.skew u v]

@[simp] theorem RealOneOneForm.toHermitian_apply (a : RealOneOneForm V) (u v : V) :
    a.toHermitian.sesq u v = a.hermitianValue u v := rfl

@[simp] theorem realOneOne_hermitian_roundtrip (a : RealOneOneForm V) :
    a.toHermitian.toRealOneOne = a := by
  ext u v
  change -(-a.form u v) = a.form u v
  ring

@[simp] theorem hermitian_realOneOne_roundtrip (h : HermitianForm V) :
    h.toRealOneOne.toHermitian = h := by
  ext u v
  apply Complex.ext
  · change -(h.sesq u (I • v)).im = (h.sesq u v).re
    simp [map_smulₛₗ]
  · change -(-(h.sesq u v).im) = (h.sesq u v).im
    ring

/-- The unrestricted, two-sided correspondence in Lemma 3.3. -/
def hermitianEquivRealOneOne : HermitianForm V ≃ RealOneOneForm V where
  toFun := HermitianForm.toRealOneOne
  invFun := RealOneOneForm.toHermitian
  left_inv := hermitian_realOneOne_roundtrip
  right_inv := realOneOne_hermitian_roundtrip

theorem hermitian_realPart_eq_metric (h : HermitianForm V) (u v : V) :
    h.realPart u v = h.toRealOneOne.form u (I • v) := by
  change (h.sesq u v).re = -(h.sesq u (I • v)).im
  simp [map_smulₛₗ]

/-- Definition 3.4, for all real (1,1) forms. -/
def RealOneOneForm.Positive (a : RealOneOneForm V) : Prop :=
  ∀ v : V, v ≠ 0 → 0 < (a.toHermitian.sesq v v).re

theorem realOneOne_positive_iff (a : RealOneOneForm V) :
    a.Positive ↔ ∀ v : V, v ≠ 0 → 0 < a.form v (I • v) := Iff.rfl

theorem remark_3_5 (a : RealOneOneForm V)
    (hg : ∀ u : V, (∀ v, a.metric u v = 0) → u = 0) :
    ∀ u : V, (∀ v, a.form u v = 0) → u = 0 := by
  intro u hu
  exact hg u (fun v => hu (I • v))

theorem positive_realOneOne_nondegenerate (a : RealOneOneForm V) (ha : a.Positive) :
    ∀ u : V, (∀ v, a.form u v = 0) → u = 0 := by
  intro u hu
  by_contra hn
  exact (ne_of_gt (ha u hn)) (hu (I • u))

end CodexAIGC.Voisin.Ch03
