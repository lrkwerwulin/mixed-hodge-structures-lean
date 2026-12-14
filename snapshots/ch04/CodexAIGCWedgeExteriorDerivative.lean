import CodexAIGCFiniteAlternatingWedge
import CodexAIGCPermutationInsertion
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Equiv Equiv.Perm
open scoped BigOperators

namespace CodexAIGC.WedgeExteriorDerivative

open FiniteAlternatingWedge PermutationInsertion

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {p q : ℕ}

def signWeight : ℤˣ →* ℂ where
  toFun u := (u.val : ℂ)
  map_one' := by simp
  map_mul' u v := by simp

@[simp] theorem signWeight_value (u : ℤˣ) : signWeight u = ((u : ℤ) : ℂ) := rfl

@[simp] theorem signWeight_neg_one : signWeight (-1) = -1 := by
  simp [signWeight]

theorem fderiv_wedge (a : E → Alt p E) (b : E → Alt q E) (x : E)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (u : E) :
    (fderiv ℝ (fun y => wedge (a y) (b y)) x) u =
      wedge (fderiv ℝ a x u) (b x) + wedge (a x) (fderiv ℝ b x u) := by
  let B := (FiniteAlternatingWedge.bilinear (E := E) p q).toContinuousBilinearMap
  have h := B.fderiv_of_bilinear ha hb
  change fderiv ℝ (fun y => wedge (a y) (b y)) x = _ at h
  rw [h]
  change wedge (a x) (fderiv ℝ b x u) + wedge (fderiv ℝ a x u) (b x) = _
  exact add_comm _ _

def leftDerivative (a : E → Alt p E) (b : E → Alt q E) (x u : E)
    (w : Fin (p + q) → E) : ℂ :=
  fderiv ℝ a x u (fun i => w (Fin.castAdd q i)) * b x (fun j => w (Fin.natAdd p j))

def rightDerivative (a : E → Alt p E) (b : E → Alt q E) (x u : E)
    (w : Fin (p + q) → E) : ℂ :=
  a x (fun i => w (Fin.castAdd q i)) * fderiv ℝ b x u (fun j => w (Fin.natAdd p j))

def alternatingSum {n : ℕ} (F : E → (Fin n → E) → ℂ) (v : Fin (n + 1) → E) : ℂ :=
  ∑ s : Perm (Fin (n + 1)), signWeight (Perm.sign s) *
    F (v (s 0)) (fun j => v (s j.succ))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem alternatingSum_add {n : ℕ} (F G : E → (Fin n → E) → ℂ) (v : Fin (n + 1) → E) :
    alternatingSum (fun u w => F u w + G u w) v =
      alternatingSum F v + alternatingSum G v := by
  simp only [alternatingSum, mul_add, Finset.sum_add_distrib]

set_option maxHeartbeats 450000 in
theorem extDeriv_wedge_alternatingSum (a : E → Alt p E) (b : E → Alt q E) (x : E)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (v : Fin (p + q + 1) → E) :
    extDeriv (fun y => wedge (a y) (b y)) x v =
      ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ *
        (alternatingSum (leftDerivative a b x) v + alternatingSum (rightDerivative a b x) v) := by
  let F := fun u w => leftDerivative a b x u w + rightDerivative a b x u w
  let N := ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹
  have hvalue (u : E) (w : Fin (p + q) → E) :
      (fderiv ℝ (fun y => wedge (a y) (b y)) x) u w =
        N * ∑ s : Perm (Fin (p + q)), signWeight (Perm.sign s) * F u (w ∘ s) := by
    rw [fderiv_wedge a b x ha hb, ContinuousAlternatingMap.add_apply, wedge_apply, wedge_apply]
    change N * _ + N * _ = _
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    simp only [F, leftDerivative, rightDerivative, Function.comp_apply, signWeight_value]
    ring
  change _ = N * (alternatingSum (leftDerivative a b x) v + alternatingSum (rightDerivative a b x) v)
  rw [← alternatingSum_add]
  change _ = N * alternatingSum F v
  unfold alternatingSum
  rw [sum_head signWeight v F, Finset.mul_sum, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hvalue (v i) (i.removeNth v)]
  simp only [← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one,
    smul_eq_mul, signWeight_neg_one]
  rw [mul_left_comm]
  rfl

end CodexAIGC.WedgeExteriorDerivative

#print axioms CodexAIGC.WedgeExteriorDerivative.extDeriv_wedge_alternatingSum

