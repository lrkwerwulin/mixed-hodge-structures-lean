import CodexAIGCSec02ResidueCoordinateContraction
import CodexAIGCLogCoordinateTransport
import CodexAIGCWeightedLogDerivative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.Sec02ResidueCoordinateContraction

open ContinuousAlternatingMap ComplexAnalysis ComplexAlternatingWedge
open LogCoordinateTransport

private abbrev Coord (d : ℕ) := Fin d → ℂ

private theorem removeNth_tail {G : Type*} {k q : ℕ} (normal : Fin k → G) (v : Fin (q + 1) → G)
    (i : Fin (q + 1)) :
    Fin.removeNth (n := k + q) (α := fun _ => G) (Fin.natAdd k i)
      (Fin.append (m := k) (n := q + 1) normal v) =
      Fin.append (m := k) (n := q) normal (Fin.removeNth (n := q) (α := fun _ => G) i v) := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · have h : (Fin.castAdd q a).castSucc < Fin.natAdd k i := by
      change a.val < k + i.val
      omega
    have he : (Fin.castAdd q a).castSucc = Fin.castAdd (q + 1) a := Fin.ext rfl
    simp only [Fin.removeNth, Fin.succAbove_of_castSucc_lt _ _ h, he, Fin.append_left]
  · have hleft (h : b.castSucc < i) :
        (Fin.natAdd k b).castSucc < Fin.natAdd k i := by
      change k + b.val < k + i.val
      exact Nat.add_lt_add_left h k
    have hright (h : i ≤ b.castSucc) :
        Fin.natAdd k i ≤ (Fin.natAdd k b).castSucc := by
      change k + i.val ≤ k + b.val
      exact Nat.add_le_add_left h k
    by_cases h : b.castSucc < i
    · have he : (Fin.natAdd k b).castSucc = Fin.natAdd k b.castSucc := Fin.ext rfl
      simp only [Fin.removeNth, Fin.succAbove_of_castSucc_lt _ _ (hleft h),
        Fin.succAbove_of_castSucc_lt _ _ h, he, Fin.append_right]
    · have he : (Fin.natAdd k b).succ = Fin.natAdd k b.succ := Fin.ext (by
        change k + b.val + 1 = k + (b.val + 1)
        omega)
      simp only [Fin.removeNth, Fin.succAbove_of_le_castSucc _ _ (hright (le_of_not_gt h)),
        Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h), he, Fin.append_right]

private theorem weightedDerivative_formula {d p : ℕ} (S : Finset (Fin d))
    (A : Coord d → Alt p (Coord d)) (z : Coord d) :
    weightedDerivative S A z =
      alternatizeUncurryFin ((fderiv ℂ A z).comp (logCoordinateScaling S z)) := by
  unfold weightedDerivative
  apply congrArg alternatizeUncurryFin
  apply congrArg (fun t => (fderiv ℂ A z).comp t)
  apply ContinuousLinearMap.ext
  intro v
  funext i
  exact (logCoordinateScaling_apply S z v i).symm

theorem analytic_contract_on_slice {k q d m : ℕ} (normal : Fin k → Coord d)
    (e : Coord m →L[ℂ] Coord d) {A : Coord d → Alt (k + q) (Coord d)}
    {w : Coord m} (hA : AnalyticAt ℂ A (e w)) :
    AnalyticAt ℂ (fun u => contract (q := q) normal e (A (e u))) w := by
  change AnalyticAt ℂ ((contract (q := q) normal e) ∘ (A ∘ e)) w
  have hAe : AnalyticAt ℂ (A ∘ e) w := hA.comp (e.analyticAt w)
  exact ((contract (q := q) normal e).analyticAt ((A ∘ e) w)).comp hAe

/-- For a coordinate slice, the normal directions contribute zero to the
weighted exterior derivative. The remaining terms give the normal-degree sign. -/
theorem contract_weightedDerivative {k q d m : ℕ} (S : Finset (Fin d))
    (T : Finset (Fin m)) (normal : Fin k → Coord d) (e : Coord m →L[ℂ] Coord d)
    {A : Coord d → Alt (k + q) (Coord d)} {w : Coord m}
    (hA : DifferentiableAt ℂ A (e w))
    (hn : ∀ i, logCoordinateScaling S (e w) (normal i) = 0)
    (ht : ∀ v, logCoordinateScaling S (e w) (e v) = e (logCoordinateScaling T w v)) :
    contract (q := q + 1) normal e (weightedDerivative (p := k + q) S A (e w)) =
      (-1 : ℂ)^k • weightedDerivative T (fun u => contract (q := q) normal e (A (e u))) w := by
  have hAe : HasFDerivAt (A ∘ e) ((fderiv ℂ A (e w)).comp e) w :=
    hA.hasFDerivAt.comp w e.hasFDerivAt
  have hderiv : fderiv ℂ (fun u => contract (q := q) normal e (A (e u))) w =
      (contract (q := q) normal e).comp ((fderiv ℂ A (e w)).comp e) :=
    ((contract (q := q) normal e).hasFDerivAt.comp w hAe).fderiv
  apply ContinuousAlternatingMap.ext
  intro v
  let L : Coord d →L[ℂ] Alt (k + q) (Coord d) :=
    (fderiv ℂ A (e w)).comp (logCoordinateScaling S (e w))
  let R : Coord m →L[ℂ] Alt q (Coord m) :=
    (fderiv ℂ (fun u => contract (q := q) normal e (A (e u))) w).comp
      (logCoordinateScaling T w)
  let u : Fin ((k + q) + 1) → Coord d := Fin.append (m := k) (n := q + 1) normal (fun j => e (v j))
  rw [contract_apply, weightedDerivative_formula, weightedDerivative_formula,
    ContinuousAlternatingMap.smul_apply]
  change alternatizeUncurryFin (n := k + q) L u = (-1 : ℂ)^k • alternatizeUncurryFin R v
  rw [alternatizeUncurryFin_apply L u, alternatizeUncurryFin_apply R v]
  let t : Fin (k + (q + 1)) → ℂ := fun i =>
    (-1 : ℤ)^i.val • L (u i) (Fin.removeNth (n := k + q) (α := fun _ => Coord d) i u)
  change (∑ i : Fin (k + (q + 1)), t i) = _
  rw [Fin.sum_univ_add t]
  simp only [t, L, R, u, Fin.append_left, ContinuousLinearMap.comp_apply, hn, _root_.map_zero,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_add,
    Fin.append_right, ht, hderiv, contract_apply, removeNth_tail]
  have hs : (-1 : ℂ)^k = Int.cast ((-1 : ℤ)^k) := by simp
  rw [hs, Int.cast_smul_eq_zsmul ℂ, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((-1 : ℤ) ^ (k + i.val)) • _ = ((-1 : ℤ)^k) • (((-1 : ℤ)^i.val) • _)
  rw [pow_add, mul_smul] <;> rfl

#print axioms analytic_contract_on_slice
#print axioms contract_weightedDerivative

end CodexAIGC.Sec02ResidueCoordinateContraction
