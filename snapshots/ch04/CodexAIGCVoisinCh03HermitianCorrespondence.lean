import CodexAIGCVoisinCh03HermitianForms
import CodexAIGCVoisinCh02TwoFormTypeCriterion
import Mathlib.Tactic.FinCases

/-! Lemma 3.3 with the actual tensor-product type-(1,1) condition and
actual alternating two-covectors. No positive-definiteness is assumed. -/
noncomputable section
open Complex

namespace CodexAIGC.Voisin.Ch03
open CodexAIGC.Voisin.Ch02

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
  [IsScalarTower ℝ ℂ V]

def complexILinear : V →ₗ[ℝ] V where
  toFun u := I • u
  map_add' := smul_add I
  map_smul' r u := smul_comm I r u

@[simp] theorem complexILinear_apply (v : V) : complexILinear v = I • v := rfl

theorem complexILinear_square : (complexILinear (V := V)).comp complexILinear = -LinearMap.id := by
  ext v
  simp [smul_smul]

def RealOneOneForm.toAlternating (a : RealOneOneForm V) : V [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun v := a.form (v 0) (v 1)
  map_update_add' v i u w := by
    fin_cases i <;> simp [LinearMap.map_add₂]
  map_update_smul' v i c u := by
    fin_cases i <;> simp [LinearMap.map_smul₂]
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change a.form (v 0) (v 1) = 0
      have h : v 0 = v 1 := hv
      rw [h]
      exact a.diagonal (v 1)
    · change a.form (v 0) (v 1) = 0
      have h : v 1 = v 0 := hv
      rw [h]
      exact a.diagonal (v 0)
    · exact (hij rfl).elim

@[simp] theorem RealOneOneForm.toAlternating_apply (a : RealOneOneForm V) (u v : V) :
    a.toAlternating ![u,v] = a.form u v := rfl

theorem update_pair_zero (u v w : V) : Function.update ![u,v] (0 : Fin 2) w = ![w,v] := by
  ext i
  fin_cases i <;> simp

theorem update_pair_one (u v w : V) : Function.update ![u,v] (1 : Fin 2) w = ![u,w] := by
  ext i
  fin_cases i <;> simp

def alternatingToBilinear (a : V [⋀^Fin 2]→ₗ[ℝ] ℝ) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun u v => a ![u,v])
    (by
      intro u w v
      simpa only [update_pair_zero] using a.map_update_add ![u,v] (0 : Fin 2) u w)
    (by
      intro c u v
      simpa only [update_pair_zero, smul_eq_mul] using a.map_update_smul ![u,v] (0 : Fin 2) c u)
    (by
      intro u v w
      simpa only [update_pair_one] using a.map_update_add ![u,v] (1 : Fin 2) v w)
    (by
      intro c u v
      simpa only [update_pair_one, smul_eq_mul] using a.map_update_smul ![u,v] (1 : Fin 2) c v)

@[simp] theorem alternatingToBilinear_toAlternating (a : RealOneOneForm V) :
    alternatingToBilinear a.toAlternating = a.form := by
  ext u v
  rfl

def RealTypeOneOneCovector :=
  {a : V [⋀^Fin 2]→ₗ[ℝ] ℝ //
    BilinearIsTypeOneOne (complexILinear (V := V)) (alternatingToBilinear a)}

theorem realOneOneForm_genuine_type (a : RealOneOneForm V) :
    BilinearIsTypeOneOne (complexILinear (V := V)) a.form :=
  bilinear_typeOneOne_of_invariant _ _ a.invariant

def realOneOneEquivTypeCovector : RealOneOneForm V ≃ RealTypeOneOneCovector (V := V) where
  toFun a := ⟨a.toAlternating, by
    rw [alternatingToBilinear_toAlternating]
    exact realOneOneForm_genuine_type a⟩
  invFun a :=
    { form := alternatingToBilinear a.val
      skew := by
        intro u v
        have h := a.val.map_swap ![u,v] (i := (0 : Fin 2)) (j := 1) (by decide)
        have he : (![u,v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v,u] := by
          ext i
          fin_cases i <;> simp
        rw [he] at h
        change a.val ![u,v] = -a.val ![v,u]
        linarith
      invariant := bilinear_invariant_of_typeOneOne complexILinear complexILinear_square _ a.property }
  left_inv a := by
    ext u v
    rfl
  right_inv a := by
    apply Subtype.ext
    ext v
    change a.val ![v 0,v 1] = a.val v
    congr 1
    ext i
    fin_cases i <;> rfl

/-- The complete identification of Lemma 3.3 in the book's tensor-product
meaning of a real form of type (1,1). -/
def lemma_3_3 : HermitianForm V ≃ RealTypeOneOneCovector (V := V) :=
  hermitianEquivRealOneOne.trans realOneOneEquivTypeCovector

theorem lemma_3_3_value (h : HermitianForm V) (u v : V) :
    (lemma_3_3 h).val ![u,v] = -(h.sesq u v).im := rfl

end CodexAIGC.Voisin.Ch03
