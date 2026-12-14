import CodexAIGCKoszulBranchDlogNormalization
import CodexAIGCKoszulConstructionBase

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Opposite
open scoped BigOperators TensorProduct

namespace CodexAIGC.KoszulBranchCycles

open MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- The original exponential is normalized by the Tate period, so the
actual constant one is in its kernel. -/
theorem exponential_one (V : Opens X.space) : exponentialRationalRaw D V 1 = 0 := by
  have hs : exponentialDivisorialSection D V 1 = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change Complex.exp (MixedHodge.TateComplexLattice.periodBase * (1 : ℂ)) = 1
    simpa only [mul_one, MixedHodge.TateComplexLattice.periodBase, Complex.ofReal_mul,
      Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
  have he : exponentialRaw D V 1 = 0 := by
    change Additive.ofMul (Algebra.GrothendieckGroup.of (exponentialDivisorialSection D V 1)) = 0
    rw [hs, map_one]
    rfl
  change (1 : ℚ) ⊗ₜ[ℤ] exponentialRaw D V 1 = 0
  rw [he, TensorProduct.tmul_zero]

/-- These are actual cycles of the chosen finite Koszul complex, in every
degree at most its weight, including its top degree. In particular this
applies to the actual branch classes normalized by the comparison map. -/
theorem ones_pure_closed (p q : ℕ) (hq : q ≤ p) (V : Opens X.space)
    (y : Fin q → DivisorialGroupRationalRaw D V) :
    (((koszulModel D p).complex.d q (q+1)).hom.app (op V)).hom
      ((koszulModel D p).toKoszulTerms.pure q hq V (fun _ => 1) y) = 0 := by
  by_cases hlt : q < p
  · rw [(koszulModel D p).differential_formula q hlt V (fun _ => 1) y]
    apply Finset.sum_eq_zero
    intro i hi
    rw [exponential_one D V]
    have hy : exteriorPower.ιMulti ℚ (q+1) (prependFunction 0 y) = 0 :=
      (exteriorPower.ιMulti ℚ (q+1)).map_coord_zero 0 rfl
    unfold KoszulTerms.pure koszulPureTensor
    rw [hy, TensorProduct.tmul_zero, map_zero, map_zero]
  · have hz : (koszulModel D p).complex.d q (q+1) = 0 :=
      ((koszulModel D p).above (q+1) (by omega)).eq_of_tgt _ _
    rw [hz]
    rfl

end CodexAIGC.KoszulBranchCycles

#print axioms CodexAIGC.KoszulBranchCycles.exponential_one
#print axioms CodexAIGC.KoszulBranchCycles.ones_pure_closed
