import CodexAIGCScalarWedgeDifferential
import CodexAIGCAlternatingCoordinateExpansion

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.LogarithmicFactorDerivative

open AlternatingCoordinateExpansion ComplexAlternatingWedge RightWedgeAlternatize

variable {d : ℕ}

abbrev Form (d p : ℕ) := E d [⋀^Fin p]→L[ℂ] ℂ

/-- The logarithmic covector for an actual branch coordinate. -/
def covector (i : Fin d) (z : E d) : Form d 1 :=
  (z i)⁻¹ • one (ContinuousLinearMap.proj i)

/-- Add the specified logarithmic factors on the right, in their given order. -/
def append {p : ℕ} (a : E d → Form d p) :
    (m : ℕ) → (Fin m → Fin d) → E d → Form d (p+m)
  | 0, _ => a
  | m+1, J => fun z => wedge (p := p+m) (q := 1)
      (append a m (Fin.init J) z) (covector (J (Fin.last m)) z)

private theorem analytic_covector (i : Fin d) {z : E d} (hi : z i ≠ 0) :
    AnalyticAt ℂ (covector i) z := by
  let l : E d →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have h := (l.analyticAt z).inv hi
  have hc : AnalyticAt ℂ (fun _ : E d => one l) z := analyticAt_const
  exact h.smul hc

theorem analyticAt {p : ℕ} {a : E d → Form d p} {z : E d} (ha : AnalyticAt ℂ a z) :
    ∀ (m : ℕ) (J : Fin m → Fin d), (∀ i, z (J i) ≠ 0) → AnalyticAt ℂ (append a m J) z := by
  intro m
  induction m with
  | zero => intro J _; exact ha
  | succ m ih =>
    intro J hJ
    let A := append a m (Fin.init J)
    let b := covector (J (Fin.last m))
    have hA := ih (Fin.init J) (fun i => hJ i.castSucc)
    have hb := analytic_covector (J (Fin.last m)) (hJ _)
    exact (ComplexAlternatingWedge.analyticAt _ _ (A z, b z)).comp₂ hA hb

private theorem cast_wedge {p q : ℕ} (h : p = q) (a : Form d p) (b : Form d 1) :
    cast (congrArg (Form d) (congrArg Nat.succ h)) (wedge a b) =
      wedge (cast (congrArg (Form d) h) a) b := by
  subst q
  rfl

/-- Exterior differentiation of the coefficient form commutes with adding
logarithmic factors on the right on the actual punctured coordinates. -/
theorem exterior {p : ℕ} {a : E d → Form d p} {z : E d} (ha : AnalyticAt ℂ a z) :
    ∀ (m : ℕ) (J : Fin m → Fin d), (∀ i, z (J i) ≠ 0) →
      cast (congrArg (Form d) (Nat.succ_add p m)) (append (extDeriv a) m J z) =
        extDeriv (append a m J) z := by
  intro m
  induction m with
  | zero => intro J _; rfl
  | succ m ih =>
    intro J hJ
    let K := Fin.init J
    let j := J (Fin.last m)
    let l : E d →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have hK : ∀ i, z (K i) ≠ 0 := fun i => hJ i.castSucc
    change cast (congrArg (Form d) (congrArg Nat.succ (Nat.succ_add p m)))
        (wedge (append (extDeriv a) m K z) (covector j z)) =
      extDeriv (fun y => wedge (append a m K y) (covector j y)) z
    rw [cast_wedge (Nat.succ_add p m), ih K hK]
    exact (ScalarWedgeDifferential.right_inverse l (append a m K) z
      (analyticAt ha m K hK).differentiableAt (hJ _)).symm

#print axioms exterior

end CodexAIGC.LogarithmicFactorDerivative
