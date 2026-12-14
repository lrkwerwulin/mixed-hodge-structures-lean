import CodexAIGCLogarithmicCommonDenominator
import CodexAIGCLogarithmicNormalExpansion

noncomputable section
set_option autoImplicit false
open scoped Topology BigOperators
open Filter

namespace CodexAIGC.LogarithmicCorrectionCalculus

open AlternatingCoordinateExpansion ComplexAlternatingWedge LogarithmicFactorDerivative
  LogarithmicCoordinateWeight

variable {d p m : ℕ}

/-- A normalized expansion depends only on the function near the center
away from the coordinates used in the denominator. -/
theorem transfer {B : Finset (Fin d)} {x : E d} {f g : E d → ℂ}
    (h : Expansion B m x f)
    (hfg : ∀ᶠ z in 𝓝 x, (∀ i ∈ B, z i ≠ 0) → f z = g z) :
    Expansion B m x g := by
  obtain ⟨a,ha,he⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [he,hfg] with z hz hz' hn
  rw [← hz' hn]
  exact hz hn

theorem subtract {B : Finset (Fin d)} {x : E d} {f g : E d → ℂ}
    (hf : Expansion B m x f) (hg : Expansion B m x g) :
    Expansion B m x (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add (hg.scale (-1))

theorem cast_sub {r : ℕ} (h : p = r) (a b : Form d p) :
    cast (congrArg (Form d) h) (a - b) =
      cast (congrArg (Form d) h) a - cast (congrArg (Form d) h) b := by
  subst r
  rfl

theorem cast_apply {r : ℕ} (h : p = r) (a : Form d p) (v : Fin r → E d) :
    (cast (congrArg (Form d) h) a) v = a (fun j => v (Fin.cast h j)) := by
  subst r
  rfl

private theorem wedge_sub {q : ℕ} (a b : Form d p) (c : Form d q) :
    wedge (a - b) c = wedge a c - wedge b c := by
  rw [sub_eq_add_neg, wedge_add_left, sub_eq_add_neg]
  congr 1
  rw [← neg_one_smul ℂ b, wedge_smul_left]
  exact neg_one_smul ℂ (wedge b c)

private theorem append_sub (a b : E d → Form d p) (z : E d) :
    ∀ (k : ℕ) (J : Fin k → Fin d), append (fun w => a w - b w) k J z =
      append a k J z - append b k J z := by
  intro k
  induction k with
  | zero => intro J; rfl
  | succ k ih =>
    intro J
    change wedge (append (fun w => a w - b w) k (Fin.init J) z) (covector (J (Fin.last k)) z) =
      wedge (append a k (Fin.init J) z) (covector (J (Fin.last k)) z) -
      wedge (append b k (Fin.init J) z) (covector (J (Fin.last k)) z)
    rw [ih (Fin.init J), wedge_sub]

/-- Subtracting a correction on each face subtracts the corresponding
normal sum, with the same ordering of the logarithmic factors. -/
theorem normal_sub {ι : Type} [Fintype ι] (J : ι → Fin m → Fin d)
    (a b : ι → E d → Form d p) (z : E d) :
    LogarithmicNormalExpansion.sum J (fun i w => a i w - b i w) z =
      LogarithmicNormalExpansion.sum J a z - LogarithmicNormalExpansion.sum J b z := by
  simp only [LogarithmicNormalExpansion.sum, append_sub, Finset.sum_sub_distrib]

#print axioms transfer
#print axioms subtract
#print axioms cast_apply
#print axioms normal_sub

end CodexAIGC.LogarithmicCorrectionCalculus
