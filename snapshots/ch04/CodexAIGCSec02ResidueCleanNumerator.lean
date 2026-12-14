import CodexAIGCSec02ResidueCoordinateContraction
import CodexAIGCAlternatingCoordinateAnalytic
import CodexAIGCCoordinatePoleIdentity
import CodexAIGCWeightedLogDerivative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter ContinuousAlternatingMap
open scoped BigOperators Topology

namespace CodexAIGC.Sec02ResidueCleanNumerator

open ComplexAnalysis ComplexAlternatingWedge CoordinatePoleIdentity
open Sec02ResidueCoordinateContraction

private abbrev Coord (d : ℕ) := Fin d → ℂ

/-- In a chart with exactly the ordered normal branches, contracting a
holomorphic numerator gives the contraction of the normalized coefficients. -/
theorem contract_eq {d m k q : ℕ} (hk : k ≤ d) (S : Finset (Fin d))
    (hS : ∀ i : Fin d, i ∈ S ↔ i.val < k) (e : Coord m →L[ℂ] Coord d)
    (he : ∀ v (i : Fin k), e v (Fin.castLE hk i) = 0)
    {x : Coord d} {A B N : Coord d → Alt (k + q) (Coord d)}
    (hB : AnalyticAt ℂ B x) (hN : AnalyticAt ℂ N x)
    (hb₀ : ∀ᶠ z in 𝓝 x, product S z ≠ 0 → ∀ v : Fin (k + q) → Coord d,
      B z v = A z (fun j => logCoordinateScaling S z (v j)))
    (hn₀ : ∀ᶠ z in 𝓝 x, product S z ≠ 0 → N z = product S z • A z) :
    contract (fun i : Fin k => Pi.single (Fin.castLE hk i) 1) e (N x) =
      contract (fun i : Fin k => Pi.single (Fin.castLE hk i) 1) e (B x) := by
  classical
  let normal (i : Fin k) : Coord d := Pi.single (Fin.castLE hk i) 1
  have hS_eq : S = Finset.univ.image (Fin.castLE hk) := by
    ext i
    rw [hS, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · rintro ⟨j, _, rfl⟩
      exact j.isLt
  have hprod (z : Coord d) : (∏ j : Fin k, z (Fin.castLE hk j)) = product S z := by
    rw [product, hS_eq, Finset.prod_image]
    intro i _ j _ h
    have hv := congrArg (fun t : Fin d => t.val) h
    exact Fin.ext hv
  have hnormal (z : Coord d) (j : Fin k) :
      logCoordinateScaling S z (normal j) = z (Fin.castLE hk j) • normal j := by
    funext i
    rw [logCoordinateScaling_apply]
    by_cases hi : i = Fin.castLE hk j
    · subst i
      have hj : Fin.castLE hk j ∈ S := (hS _).2 j.isLt
      simp only [if_pos hj, Pi.smul_apply, smul_eq_mul]
    · simp only [normal, Pi.smul_apply, Pi.single_eq_of_ne hi, mul_zero, smul_zero]
  have htangent (z : Coord d) (v : Coord m) : logCoordinateScaling S z (e v) = e v := by
    funext i
    rw [logCoordinateScaling_apply]
    by_cases hi : i ∈ S
    · let j : Fin k := ⟨i.val, (hS i).1 hi⟩
      have hj : i = Fin.castLE hk j := Fin.ext rfl
      rw [hj, he v j, mul_zero]
    · rw [if_neg hi, one_mul]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [contract_apply, contract_apply]
  let u := Fin.append normal (fun j => e (v j))
  let L := AlternatingCoordinateAnalytic.evaluation u
  have hNu : AnalyticAt ℂ (fun z => N z u) x := (L.analyticAt (N x)).comp hN
  have hBu : AnalyticAt ℂ (fun z => B z u) x := (L.analyticAt (B x)).comp hB
  change N x u = B x u
  refine CoordinateProductDense.extend_equality S x hNu.continuousAt hBu.continuousAt ?_
  filter_upwards [hb₀, hn₀] with z hzB hzN hne
  let s : Fin (k + q) → ℂ := Fin.append (fun j => z (Fin.castLE hk j)) (fun _ => 1)
  have htuples : (fun j => logCoordinateScaling S z (u j)) = fun j => s j • u j := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [u, s, Fin.append_left] using hnormal z i
    · simp only [u, s, Fin.append_right, htangent, one_smul]
  have hs : ∏ j, s j = product S z := by
    rw [Fin.prod_univ_add]
    simp only [s, Fin.append_left, Fin.append_right, Finset.prod_const_one, mul_one, hprod]
  rw [hzN hne, hzB hne u, htuples, ContinuousAlternatingMap.map_smul_univ, hs,
    ContinuousAlternatingMap.smul_apply]

#print axioms contract_eq

end CodexAIGC.Sec02ResidueCleanNumerator
