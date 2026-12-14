import CodexAIGCLocalSmoothDifferentialForms
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Actual forms on a coordinate domain. Representatives which agree on
the domain give the same quotient element; no values outside the domain
are required to satisfy a differential identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def vanishingSubmodule (U : Set E) (n : ℕ) : Submodule ℝ (SmoothFormOnRaw E U n) where
  carrier := {α | ∀ x ∈ U, α x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro α β hα hβ x hx
    change α x + β x = 0
    rw [hα x hx, hβ x hx, add_zero]
  smul_mem' := by
    intro c α hα x hx
    change c • α x = 0
    rw [hα x hx, smul_zero]

local instance domainHasQuotient (U : Set E) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw E U n) (Submodule ℝ (SmoothFormOnRaw E U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw E U n)

abbrev FormOn (U : Set E) (n : ℕ) :=
  SmoothFormOnRaw E U n ⧸ vanishingSubmodule E U n

variable {E}

theorem class_eq_iff {U : Set E} {n : ℕ} (α β : SmoothFormOnRaw E U n) :
    (Submodule.Quotient.mk α : FormOn E U n) = Submodule.Quotient.mk β ↔
      Set.EqOn (α : E → E [⋀^Fin n]→L[ℝ] ℝ) β U := by
  rw [Submodule.Quotient.eq]
  constructor
  · intro h x hx
    exact sub_eq_zero.mp (h x hx)
  · intro h x hx
    exact sub_eq_zero.mpr (h hx)

theorem class_eq_zero_iff {U : Set E} {n : ℕ} (α : SmoothFormOnRaw E U n) :
    (Submodule.Quotient.mk α : FormOn E U n) = 0 ↔ ∀ x ∈ U, α x = 0 := by
  change (Submodule.Quotient.mk α : FormOn E U n) =
    Submodule.Quotient.mk (0 : SmoothFormOnRaw E U n) ↔
      Set.EqOn (α : E → E [⋀^Fin n]→L[ℝ] ℝ) 0 U
  exact class_eq_iff α 0

def rawEvaluation {U : Set E} (n : ℕ) (x : E) :
    SmoothFormOnRaw E U n →ₗ[ℝ] E [⋀^Fin n]→L[ℝ] ℝ where
  toFun α := α x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evaluation {U : Set E} (n : ℕ) (x : E) (hx : x ∈ U) :
    FormOn E U n → E [⋀^Fin n]→L[ℝ] ℝ :=
  Quotient.lift (fun α : SmoothFormOnRaw E U n => α x) (by
    intro α β h
    exact ((class_eq_iff α β).mp (Quotient.sound h)) hx)

@[simp] theorem evaluation_mk {U : Set E} (n : ℕ) (x : E) (hx : x ∈ U)
    (α : SmoothFormOnRaw E U n) : evaluation n x hx (Submodule.Quotient.mk α) = α x := rfl

end CodexAIGC.MixedHodge.LocalDifferentialForms
