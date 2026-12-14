import CodexAIGCStacksCoordinateProductDerivative
import CodexAIGCAlternatingCoordinateAnalytic
import CodexAIGCRightWedgeAlternatize
import CodexAIGCAnalyticCoordinateProductDivision

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Topology
open Filter
namespace CodexAIGC.StacksLogCoefficientDivision
open AlternatingCoordinateExpansion CoordinatePoleIdentity ComplexAlternatingWedge
open ContinuousAlternatingMap
attribute [local instance] Classical.propDecidable

theorem at_regular {d p : ℕ} (S : Finset (Fin d)) (z : E d) (i : Fin d)
    (hi : i ∈ S) (hzi : z i = 0) (hgood : ∀ j, j ≠ i → z j ≠ 0)
    (B : E d → Alt p (E d)) (C : E d → Alt (p+1) (E d))
    (hId : product S z • extDeriv B z =
      alternatizeUncurryFin ((fderiv ℂ (product S) z).smulRight (B z)) + product S z • C z)
    (v : Fin p → E d) (hv : ∀ j, v j i = 0) : B z v = 0 := by
  have hP : product S z = 0 := Finset.prod_eq_zero hi hzi
  have hAlt : alternatizeUncurryFin ((fderiv ℂ (product S) z).smulRight (B z)) = 0 := by
    have hL : product S z • extDeriv B z = 0 := by
      rw [hP]
      exact zero_smul ℂ (extDeriv B z)
    have hR : product S z • C z = 0 := by
      rw [hP]
      exact zero_smul ℂ (C z : Alt (p+1) (E d))
    rw [hL,hR,add_zero] at hId
    exact hId.symm
  have hd := StacksCoordinateProductDerivative.derivative_on_hyperplane S z i hi hzi
  have hkv : ∀ j, (fderiv ℂ (product S) z) (v j) = 0 := by
    intro j
    rw [hd]
    simp only [_root_.smul_apply,ContinuousLinearMap.proj_apply,hv j,smul_zero]
  have hkw : (fderiv ℂ (product S) z) (Pi.single i 1) = product (S.erase i) z := by
    rw [hd]
    simp only [_root_.smul_apply,ContinuousLinearMap.proj_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  have h0 := congrArg (fun a : Alt (p+1) (E d) => a (Fin.snoc v (Pi.single i 1))) hAlt
  change alternatizeUncurryFin ((fderiv ℂ (product S) z).smulRight (B z))
    (Fin.snoc v (Pi.single i 1)) = 0 at h0
  rw [RightWedgeAlternatize.alt_snoc (B z) _ v (Pi.single i 1) hkv,hkw] at h0
  have hc : product (S.erase i) z ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => hgood j (Finset.mem_erase.mp hj).1)
  have hs : (-1 : ℂ)^p ≠ 0 := pow_ne_zero p (neg_ne_zero.mpr one_ne_zero)
  exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hs hc)

theorem coefficient_vanishes {d p : ℕ} (S : Finset (Fin d)) (x : E d)
    (B : E d → Alt p (E d)) (C : E d → Alt (p+1) (E d))
    (hB : AnalyticAt ℂ B x)
    (hId : ∀ᶠ z in 𝓝 x, product S z • extDeriv B z =
      alternatizeUncurryFin ((fderiv ℂ (product S) z).smulRight (B z)) + product S z • C z)
    (i : Fin d) (hi : i ∈ S) (v : Fin p → E d) (hv : ∀ j, v j i = 0) :
    ∀ᶠ z in 𝓝 x, z i = 0 → B z v = 0 := by
  filter_upwards [hB.eventually_continuousAt,hId.eventually_nhds] with y hBy hIy hy
  apply CoordinateHyperplaneDense.extend_zero i y hy
    ((AlternatingCoordinateAnalytic.evaluation v).continuous.continuousAt.comp hBy)
  filter_upwards [hIy] with z hIz hzi hgood
  exact at_regular S z i hi hzi hgood B C hIz v hv

/-- The coefficient of a simple-pole extension is divisible by every divisor coordinate
outside its wedge index. The Stacks Koszul functional computes the normal derivative. -/
theorem coefficient_division {d p : ℕ} (S : Finset (Fin d)) (x : E d)
    (B : E d → Alt p (E d)) (C : E d → Alt (p+1) (E d))
    (hB : AnalyticAt ℂ B x)
    (hId : ∀ᶠ z in 𝓝 x, product S z • extDeriv B z =
      alternatizeUncurryFin ((fderiv ℂ (product S) z).smulRight (B z)) + product S z • C z)
    (J : Fin p → Fin d) :
    ∃ g : E d → ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ z in 𝓝 x, B z (fun j => Pi.single (J j) 1) =
        (∏ i ∈ S.filter (fun i => i ∉ Set.range J), z i) * g z := by
  let v : Fin p → E d := fun j => Pi.single (J j) 1
  have ha : AnalyticAt ℂ (fun z => B z v) x := by
    exact ((AlternatingCoordinateAnalytic.evaluation v).analyticAt _).comp hB
  apply AnalyticCoordinateProductDivision.product _ x ha
  intro i hi
  obtain ⟨hSi, hJi⟩ := Finset.mem_filter.mp hi
  apply coefficient_vanishes S x B C hB hId i hSi v
  intro j
  have hji : J j ≠ i := fun h => hJi ⟨j,h⟩
  simp only [v,Pi.single_apply,if_neg hji.symm]

end CodexAIGC.StacksLogCoefficientDivision
