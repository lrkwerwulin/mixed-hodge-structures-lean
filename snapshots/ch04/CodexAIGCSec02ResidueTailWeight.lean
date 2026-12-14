import CodexAIGCSec02ResidueNormalizedDerivative
import CodexAIGCSec02ResidueCoordinateContraction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter ContinuousAlternatingMap
open scoped Topology

namespace CodexAIGC.Sec02ResidueTailWeight

open ComplexAnalysis ComplexAlternatingWedge CoordinatePoleIdentity LogCoordinateTransport
open Sec02ResidueCoordinateContraction

private abbrev Coord (d : ℕ) := Fin d → ℂ

/-- Coordinates of the ordered normal block in the ambient chart. -/
def normalIndices {k d : ℕ} (hk : k ≤ d) : Finset (Fin d) :=
  Finset.univ.image (Fin.castLE hk)

theorem mem_normalIndices {k d : ℕ} (hk : k ≤ d) (i : Fin d) :
    i ∈ normalIndices hk ↔ i.val < k := by
  simp only [normalIndices, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact j.isLt
  · intro hi
    exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩

private theorem normal_product {k d : ℕ} (hk : k ≤ d) (z : Coord d) :
    product (normalIndices hk) z = ∏ j : Fin k, z (Fin.castLE hk j) := by
  rw [product, normalIndices, Finset.prod_image]
  intro i _ j _ h
  exact Fin.ext (congrArg (fun i : Fin d => i.val) h)

private theorem weight_analytic {d p : ℕ} (T : Finset (Fin d))
    {A : Coord d → Alt p (Coord d)} {x : Coord d}
    (ha : AnalyticAt ℂ A x) (ht : product T x ≠ 0) :
    AnalyticAt ℂ (fun z => weight T z (A z)) x := by
  classical
  let s (z : Coord d) : Coord d := fun j => if j ∈ T then (z j)⁻¹ else 1
  have hs : AnalyticAt ℂ s x := by
    apply analyticAt_pi_iff.mpr
    intro j
    by_cases hj : j ∈ T
    · have h := (ContinuousLinearMap.proj j : Coord d →L[ℂ] ℂ).analyticAt x
      simpa only [s, if_pos hj] using! h.inv (Finset.prod_ne_zero_iff.mp ht j hj)
    · simpa only [s, if_neg hj] using (analyticAt_const (v := (1 : ℂ)) (x := x))
  have h := AnalyticAlternatingPullback.analyticAt p ha ((logCoordinateScaling_analytic T (s x)).comp hs)
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  apply ContinuousAlternatingMap.ext
  intro v
  rw [weight_apply]
  change A z (fun j => logCoordinateScaling T (s z) (v j)) = _
  congr 1
  funext j i
  rw [logCoordinateScaling_apply]
  by_cases hi : i ∈ T
  · simp only [s, LogCoordinateBasis.scale, if_pos hi]
  · simp only [s, LogCoordinateBasis.scale, if_neg hi]

set_option maxHeartbeats 540000 in
/-- Contracting the cleared logarithmic coefficients divides out exactly the
normal equations. The remaining product accounts for the tail branches. -/
theorem contract_clear {d m k q : ℕ} (hk : k ≤ d) (S : Finset (Fin d))
    (hS : normalIndices hk ⊆ S) (e : Coord m →L[ℂ] Coord d)
    (he : ∀ v (i : Fin k), e v (Fin.castLE hk i) = 0)
    {A : Coord d → Alt (k + q) (Coord d)} {x : Coord d}
    (ha : AnalyticAt ℂ A x) (hx : product (S \ normalIndices hk) x ≠ 0) :
    contract (q := q) (fun i : Fin k => Pi.single (Fin.castLE hk i) 1) e (clear S A x) =
      product (S \ normalIndices hk) x •
        contract (q := q) (fun i : Fin k => Pi.single (Fin.castLE hk i) 1) e
          (weight (S \ normalIndices hk) x (A x)) := by
  classical
  let P := normalIndices hk
  let T := S \ P
  let n (j : Fin k) : Coord d := Pi.single (Fin.castLE hk j) 1
  let C := contract (q := q) n e
  have hleft := (C.analyticAt _).comp (clear_analytic S ha)
  have hright := (product_analytic T x).smul ((C.analyticAt _).comp (weight_analytic T ha hx))
  change C (clear S A x) = product T x • C (weight T x (A x))
  refine CoordinateProductDense.extend_equality S x hleft.continuousAt hright.continuousAt ?_
  filter_upwards [] with z hne
  change C (clear S A z) = product T z • C (weight T z (A z))
  rw [clear_eq S A z hne, map_smul]
  have hp : product T z * product P z = product S z := Finset.prod_sdiff hS
  suffices hweight : C (weight T z (A z)) = product P z • C (weight S z (A z)) by
    rw [hweight, smul_smul, hp]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.smul_apply]
  change weight T z (A z) (Fin.append n (fun j => e (v j))) =
    product P z • weight S z (A z) (Fin.append n (fun j => e (v j)))
  rw [weight_apply, weight_apply]
  let u := Fin.append n (fun j => e (v j))
  let a : Fin (k + q) → ℂ := Fin.append (fun j => z (Fin.castLE hk j)) (fun _ => 1)
  have hargs : (fun (j : Fin (k + q)) (i : Fin d) => LogCoordinateBasis.scale T z i * u j i) =
      fun j => a j • (fun i => LogCoordinateBasis.scale S z i * u j i) := by
    funext j i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp only [u, a, Fin.append_left, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = Fin.castLE hk l
      · subst i
        have hP : Fin.castLE hk l ∈ P := (mem_normalIndices hk _).2 l.isLt
        have hT : Fin.castLE hk l ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hP
        have hn := Finset.prod_ne_zero_iff.mp hne _ (hS hP)
        simp only [n, Pi.single_eq_same, LogCoordinateBasis.scale, if_neg hT, if_pos (hS hP),
          mul_one, mul_inv_cancel₀ hn]
      · simp only [n, Pi.single_eq_of_ne hi, mul_zero]
    · simp only [u, a, Fin.append_right, one_smul]
      by_cases hi : i ∈ P
      · let l' : Fin k := ⟨i.val, (mem_normalIndices hk i).1 hi⟩
        have hi' : i = Fin.castLE hk l' := Fin.ext rfl
        simp only [hi', he, mul_zero]
      · have hT : i ∈ T ↔ i ∈ S := by simp [T, hi]
        simp only [LogCoordinateBasis.scale, hT]
  have hprod : ∏ j, a j = product P z := by
    rw [Fin.prod_univ_add, normal_product hk]
    simp only [a, Fin.append_left, Fin.append_right, Finset.prod_const_one, mul_one]
  rw [hargs, ContinuousAlternatingMap.map_smul_univ, hprod]

#print axioms contract_clear

end CodexAIGC.Sec02ResidueTailWeight
