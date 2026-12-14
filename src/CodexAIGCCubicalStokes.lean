import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! Cubical Stokes is obtained from the genuine coordinate FTC for each
deleted-frame scalar coefficient. Only actual differentiability on the
closed box is an input; neither Stokes nor any integral identity is assumed. -/
noncomputable section
open scoped BigOperators
open Set
namespace CodexAIGC.MixedHodge.SmoothSingular
open BoxIntegral

def cubeCoordinateFrame (n : ℕ) (i : Fin (n+1)) : Fin (n+1) → ℝ := Pi.single i 1

def cubeDeletedCoefficient {n : ℕ}
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (i : Fin (n+1)) (x : Fin (n+1) → ℝ) : ℝ :=
  ω x (i.removeNth (cubeCoordinateFrame n))

def cubicalBoundaryIntegral {n : ℕ} (B : Box (Fin (n+1)))
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin (n+1), (-1 : ℝ) ^ i.val •
    (BoxIntegral.integral (B.face i) IntegrationParams.GP
      (fun x => cubeDeletedCoefficient ω i (i.insertNth (B.upper i) x)) BoxAdditiveMap.volume -
    BoxIntegral.integral (B.face i) IntegrationParams.GP
      (fun x => cubeDeletedCoefficient ω i (i.insertNth (B.lower i) x)) BoxAdditiveMap.volume)

theorem cubeDeletedCoefficient_differentiableAt {n : ℕ}
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (x : Fin (n+1) → ℝ) (hω : DifferentiableAt ℝ ω x) (i : Fin (n+1)) :
    DifferentiableAt ℝ (cubeDeletedCoefficient ω i) x :=
  (ContinuousAlternatingMap.apply ℝ (Fin (n+1) → ℝ) ℝ
    (i.removeNth (cubeCoordinateFrame n))).differentiableAt.comp x hω

theorem cubicalStokes_hasIntegral {n : ℕ} (B : Box (Fin (n+1)))
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ∀ x ∈ B.Icc, DifferentiableAt ℝ ω x) :
    BoxIntegral.HasIntegral B IntegrationParams.GP
      (fun x => extDeriv ω x (cubeCoordinateFrame n))
      BoxAdditiveMap.volume (cubicalBoundaryIntegral B ω) := by
  have hi (i : Fin (n+1)) : BoxIntegral.HasIntegral B IntegrationParams.GP
      (fun x => fderiv ℝ (cubeDeletedCoefficient ω i) x (Pi.single i 1))
      BoxAdditiveMap.volume
      (BoxIntegral.integral (B.face i) IntegrationParams.GP
        (fun x => cubeDeletedCoefficient ω i (i.insertNth (B.upper i) x)) BoxAdditiveMap.volume -
       BoxIntegral.integral (B.face i) IntegrationParams.GP
        (fun x => cubeDeletedCoefficient ω i (i.insertNth (B.lower i) x)) BoxAdditiveMap.volume) := by
    apply BoxIntegral.hasIntegral_GP_pderiv B _ _ ∅ Set.countable_empty
    · intro x hx
      exact False.elim hx
    · intro x hx
      exact (cubeDeletedCoefficient_differentiableAt ω x (hω x hx.1) i).hasFDerivAt.hasFDerivWithinAt
  have hs := BoxIntegral.HasIntegral.sum (s := Finset.univ)
    (fun i _ => (hi i).smul ((-1 : ℝ)^i.val))
  have he (x : Fin (n+1) → ℝ) (hx : x ∈ B.Icc) :
      (∑ i : Fin (n+1), (-1 : ℝ)^i.val •
        fderiv ℝ (cubeDeletedCoefficient ω i) x (Pi.single i 1)) =
      extDeriv ω x (cubeCoordinateFrame n) := by
    change (∑ i : Fin (n+1), (-1 : ℝ)^i.val *
      fderiv ℝ (fun y => ω y (i.removeNth (cubeCoordinateFrame n))) x
        (cubeCoordinateFrame n i)) = _
    simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
      (extDeriv_apply (hω x hx) (cubeCoordinateFrame n)).symm
  have hs' : BoxIntegral.HasIntegral B IntegrationParams.GP
      (fun x => ∑ i : Fin (n+1), (-1 : ℝ)^i.val •
        fderiv ℝ (cubeDeletedCoefficient ω i) x (Pi.single i 1))
      BoxAdditiveMap.volume (cubicalBoundaryIntegral B ω) := by
    simpa only [cubicalBoundaryIntegral, Pi.smul_apply] using hs
  apply hs'.congr_ae _ rfl
  filter_upwards [MeasureTheory.self_mem_ae_restrict B.measurableSet_coe] with x hx
  exact he x (B.coe_subset_Icc hx)

theorem cubicalStokes_integral_eq {n : ℕ} (B : Box (Fin (n+1)))
    (ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hω : ∀ x ∈ B.Icc, DifferentiableAt ℝ ω x) :
    BoxIntegral.integral B IntegrationParams.GP
      (fun x => extDeriv ω x (cubeCoordinateFrame n)) BoxAdditiveMap.volume =
      cubicalBoundaryIntegral B ω :=
  (cubicalStokes_hasIntegral B ω hω).integral_eq

end CodexAIGC.MixedHodge.SmoothSingular
