/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in CodexAIGC.UpstreamFlatPotentials.LICENSE.
Adapted from zblore/csd-lean4, revision 46cdff1c9241cb5656a9d98cce28ef77770f5cec.
The inner-product hypothesis is removed where only complex normed linear
calculus is used. The derivation and original sources are recorded separately.
-/
import CodexAIGCUpstreamFlatKahlerPotential

/-! Actual dc and ddc on arbitrary complex normed model spaces. -/
noncomputable section
open ContinuousAlternatingMap
open scoped ContDiff
namespace CodexAIGC.Voisin.Ch02.ComplexPotentials
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def complexStructureL : E →L[ℝ] E :=
  (Complex.I • (ContinuousLinearMap.id ℂ E)).restrictScalars ℝ

@[simp] lemma complexStructureL_apply (u : E) :
    complexStructureL u = Complex.I • u := rfl

/-! ### `d`, `d^c` and `dd^c` of a potential -/

/-- The packaging of a functional as a continuous alternating `1`-form, bundled as a
continuous linear map (the vehicle for transporting smoothness). -/
noncomputable def packL : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] lemma packL_apply (f : E →L[ℝ] ℝ) (v : Fin 1 → E) :
    packL f v = f (v 0) := rfl

/-- The **1-form `dK`** of a real potential, packaged as a continuous alternating 1-form. -/
noncomputable def dForm (K : E → ℝ) : E → (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  fun x => packL (fderiv ℝ K x)

/-- The packaging is honest: `dForm K` **is** the exterior derivative of the `0`-form `K`. -/
lemma dForm_eq_extDeriv (K : E → ℝ) (x : E) :
    dForm K x
      = extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (K y)) x := by
  rw [extDeriv_constOfIsEmpty]
  ext v
  simp [dForm]

/-- **The twisted differential `d^c K`**: `(d^cK)_x v = (dK)_x (J v)`, the `1`-form obtained by
precomposing `dK` with the complex structure. -/
noncomputable def dcForm (K : E → ℝ) : E → (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  fun x => packL ((fderiv ℝ K x).comp complexStructureL)

@[simp] lemma dcForm_apply (K : E → ℝ) (x : E) (v : Fin 1 → E) :
    dcForm K x v = fderiv ℝ K x (Complex.I • v 0) := rfl

/-- **The `dd^c` two-form of a potential.** -/
noncomputable def ddcForm (K : E → ℝ) : E → (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  extDeriv (dcForm K)

/-! ### Smoothness, and ★ closedness -/

/-- Precomposition with the complex structure, as a continuous linear map on `1`-forms'
underlying functionals — the vehicle for transporting smoothness through `d^c`. -/
noncomputable def compJL : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip complexStructureL

@[simp] lemma compJL_apply (f : E →L[ℝ] ℝ) : compJL f = f.comp complexStructureL := rfl

/-- `d^c K` is smooth when `K` is: the derivative of a smooth map is smooth, and both the
precomposition with `J` and the alternating-form packaging are continuous linear. -/
lemma contDiff_dcForm {K : E → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K) :
    ContDiff ℝ (⊤ : ℕ∞) (dcForm K) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ K) := hK.fderiv_right (by simp)
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun x => compJL (fderiv ℝ K x)) :=
    (ContinuousLinearMap.contDiff compJL).comp hfd
  exact (ContinuousLinearMap.contDiff (packL (E := E))).comp hcomp

/-- `d^c K` is analytic when `K` is: the route of `contDiff_dcForm` at `ω`, where `ω + 1 = ω`, so
the derivative keeps the order (`ContDiff.fderiv_right` with `le_top`). -/
lemma contDiff_omega_dcForm {K : E → ℝ} (hK : ContDiff ℝ ω K) : ContDiff ℝ ω (dcForm K) := by
  have hfd : ContDiff ℝ ω (fderiv ℝ K) := hK.fderiv_right le_top
  have hcomp : ContDiff ℝ ω (fun x => compJL (fderiv ℝ K x)) :=
    (ContinuousLinearMap.contDiff compJL).comp hfd
  exact (ContinuousLinearMap.contDiff (packL (E := E))).comp hcomp

/-- ★ **The `dd^c` form of any smooth potential is closed.** Immediate from `d² = 0` once the
form is presented as an exterior derivative — which is what the `dd^c` construction does. -/
theorem extDeriv_ddcForm {K : E → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K) :
    extDeriv (ddcForm K) = 0 :=
  extDeriv_extDeriv (contDiff_dcForm hK) (by
    have h2 : (2 : WithTop ℕ∞) = ((2 : ℕ∞) : WithTop ℕ∞) := rfl
    simp only [minSmoothness_of_isRCLikeNormedField, h2]
    exact WithTop.coe_le_coe.mpr le_top)


end CodexAIGC.Voisin.Ch02.ComplexPotentials
