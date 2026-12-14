import CodexAIGCPeriodicCoordinatePrimitive
import Mathlib.MeasureTheory.Integral.TorusIntegral

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped Interval BigOperators

namespace CodexAIGC.AngularCubeIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def cube (n : ℕ) : Set (Fin n → ℝ) := Icc 0 1

/-- The integral on the angular cube, with every angular coordinate of period one. -/
def period {n : ℕ} (g : (Fin n → ℝ) → E) : E := ∫ x in cube n, g x

theorem integrableOn_cube {n : ℕ} {g : (Fin n → ℝ) → E} (hg : Continuous g) :
    IntegrableOn g (cube n) :=
  hg.continuousOn.integrableOn_compact isCompact_Icc

@[simp]
theorem period_const {n : ℕ} (value : E) : period (fun _ : Fin n → ℝ => value) = value := by
  rw [period, setIntegral_const]
  have hVolume : (volume (cube n)).toReal = 1 := by
    simpa [cube, Pi.zero_def, Pi.one_def] using
      (Real.volume_Icc_pi_toReal (a := (0 : Fin n → ℝ))
        (b := (1 : Fin n → ℝ)) (fun _ => zero_le_one))
  simp [measureReal_def, hVolume]

/-- An angular derivative contributes zero to the period if its primitive is
periodic in the differentiated coordinate. -/
theorem period_coordinateDerivative {n : ℕ} (i : Fin (n + 1))
    {f g : (Fin (n + 1) → ℝ) → E} (hg : Continuous g)
    (hPer : ∀ y, Function.Periodic (fun t => f (i.insertNth t y)) 1)
    (hD : ∀ y t, HasDerivAt (fun s => f (i.insertNth s y)) (g (i.insertNth t y)) t) :
    period g = 0 := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _
  have hpre : e ⁻¹' cube (n + 1) = Icc 0 1 ×ˢ cube n :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  have hProduct : IntegrableOn (fun z : ℝ × (Fin n → ℝ) => g (e z))
      (Icc 0 1 ×ˢ cube n) (volume.prod volume) := by
    have h := integrableOn_cube hg
    rw [← hem.integrableOn_comp_preimage e.measurableEmbedding, hpre,
      Measure.volume_eq_prod] at h
    exact h
  let F : (Fin n → ℝ) × ℝ → E := fun z => g (e z.swap)
  have hSwap : IntegrableOn F (cube n ×ˢ Icc 0 1) (volume.prod volume) :=
    hProduct.swap
  rw [period, ← hem.map_eq, setIntegral_map_equiv, hpre, Measure.volume_eq_prod,
    ← setIntegral_prod_swap (Icc (0 : ℝ) 1) (cube n) (fun z => g (e z)),
    setIntegral_prod F hSwap]
  have hSlice (y : Fin n → ℝ) : (∫ t in Icc (0 : ℝ) 1, F (y, t)) = 0 := by
    have hContinuous : Continuous (fun t => g (i.insertNth t y)) := by
      apply hg.comp
      apply continuous_pi
      refine (Fin.forall_iff_succAbove (P := fun j => Continuous (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y j)) i).mpr ?_
      constructor
      · rw [show (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y i) = id from
          funext (fun t => by simp only [Fin.insertNth_apply_same, id_eq])]
        exact continuous_id
      · intro j
        simpa using (continuous_const : Continuous (fun _ : ℝ => y j))
    have hMean := PeriodicCoordinatePrimitive.mean_derivative hContinuous (hPer y) (hD y)
    rw [PeriodicCoordinatePrimitive.mean,
      intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioc_ae_eq_Icc] at hMean
    exact hMean
  simp_rw [hSlice]
  exact integral_zero _ _

/-- A constant top coefficient that is the sum of derivatives of periodic
coefficients must vanish. -/
theorem constant_eq_zero_of_coordinateDerivatives {n : ℕ}
    {f g : Fin (n + 1) → (Fin (n + 1) → ℝ) → E}
    (hg : ∀ i, Continuous (g i))
    (hPer : ∀ i y, Function.Periodic (fun t => f i (i.insertNth t y)) 1)
    (hD : ∀ i y t, HasDerivAt (fun s => f i (i.insertNth s y))
      (g i (i.insertNth t y)) t)
    {value : E} (hvalue : ∀ x, value = ∑ i, g i x) : value = 0 := by
  calc
    value = period (fun _ : Fin (n + 1) → ℝ => value) := (period_const value).symm
    _ = period (fun x => ∑ i, g i x) := congrArg period (funext hvalue)
    _ = ∑ i, period (g i) := integral_finsetSum _ (fun i _ => integrableOn_cube (hg i))
    _ = 0 := by simp only [period_coordinateDerivative _ (hg _) (hPer _) (hD _),
      Finset.sum_const_zero]

#print axioms period_const
#print axioms period_coordinateDerivative
#print axioms constant_eq_zero_of_coordinateDerivatives

end CodexAIGC.AngularCubeIntegral