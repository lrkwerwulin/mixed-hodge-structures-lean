import CodexAIGCPetersSteenbrinkCh04Sec04LogDifferentials
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Set Filter TopologicalSpace
open scoped Topology TensorProduct
open CodexAIGC.MixedHodge CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.KoszulDlog
open HolomorphicCoordinateFunctions

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
variable (V : Opens X.space)

set_option maxHeartbeats 420000 in
/-- The normalized exponential in the original rational Koszul differential has
logarithmic derivative equal to the period times the ordinary derivative. -/
theorem exponential (f : HolomorphicFunction X V) :
    dlogRationalRaw D V (exponentialRationalRaw D V f) =
      TateComplexLattice.periodBase •
        ordinaryToLogSections D V 1 (holomorphicFunctionDerivative X V f) := by
  classical
  let m := exponentialDivisorialSection D V f
  change dlogRationalRaw D V ((1 : ℚ) ⊗ₜ[ℤ]
    Additive.ofMul (Algebra.GrothendieckGroup.of m)) = _
  change Classical.choose (exists_dlogRationalRaw D V) _ = _
  rw [(Classical.choose_spec (exists_dlogRationalRaw D V)).1]
  rw [Rat.cast_one, one_smul]
  change Classical.choose (exists_dlogGroupRaw D V) _ = _
  rw [(Classical.choose_spec (exists_dlogGroupRaw D V)).1]
  apply Subtype.ext
  apply Subtype.ext
  funext e z
  let U : Opens X.space := V ⊓ D.openComplement
  let k := TateComplexLattice.periodBase
  let a := holomorphicFunctionDerivative X V f
  let g := divisorInverse D V m
  change (DivisorialDlogCoordinates.raw (D := D) m.val g).val e z =
    k • (formRestrict X Set.inter_subset_left 1 a).val e z
  by_cases hz : z ∈ chartDomain X U e
  · have hzV : z ∈ chartDomain X V e := ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
    have hvalue : value e V m.val =ᶠ[𝓝 z] (fun w => Complex.exp (k * value e V f w)) := by
      filter_upwards [(e.val.isOpen_inter_preimage_symm isOpen_interior).mem_nhds hzV] with w hw
      rw [value_from_coordinates e V m.val w hw, value_from_coordinates e V f w hw]
      rfl
    rw [DivisorialDlogCoordinates.formula m.val g (fun _ => rfl) e z hz,
      DlogProductRule.congr hvalue]
    change _ = k • (if z ∈ chartDomain X U e then a.val e z else 0)
    rw [if_pos hz, DivisorialDlogCoordinates.derivative f e z hzV]
    have hf := (value_analytic e V f z hzV).differentiableAt.hasFDerivAt
    have hd := (hf.const_smul k).cexp
    have hd' : fderiv ℂ (fun w => Complex.exp (k * value e V f w)) z =
        Complex.exp (k * value e V f z) • k • fderiv ℂ (value e V f) z :=
      hd.fderiv
    ext v
    rw [DlogProductRule.apply_value, hd']
    change (Complex.exp (k * value e V f z))⁻¹ *
      (Complex.exp (k * value e V f z) * (k * fderiv ℂ (value e V f) z (v 0))) =
        k * fderiv ℂ (value e V f) z (v 0)
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
  · rw [(DivisorialDlogCoordinates.raw (D := D) m.val g).property.1.1 e z hz]
    have hzero : (formRestrict X Set.inter_subset_left 1 a).val e z = 0 :=
      (formRestrict X Set.inter_subset_left 1 a).property.1.1 e z hz
    rw [hzero]
    change (0 : Alt X 1) = k • (0 : Alt X 1)
    ext v
    exact (mul_zero k).symm

end CodexAIGC.KoszulDlog

#print axioms CodexAIGC.KoszulDlog.exponential