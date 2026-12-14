import CodexAIGCTatePolarizationBis
import CodexAIGCCoefficientHodgeProducts
import CodexAIGCCoefficientHodgeSubquotients
import CodexAIGCCoefficientHomBaseChange
import CodexAIGCCoefficientTateTensorNormalization

/-! The coefficient scope of 2.11 and 2.12.

The printed arbitrary-R conclusions are retained as propositions.
The valid integral conclusions keep the actual dual, Tate lattice,
orthogonal kernel and sum map, and explicitly require the relevant
pairing to be perfect. Field-only replacements are not used as aliases
for arbitrary coefficient rings.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open scoped TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02.IntegralPolarization

variable {R : Subring ℝ} [IsNoetherianRing R]
variable {V U : Type} [AddCommGroup V] [Module R V] [Module.Finite R V]
  [AddCommGroup U] [Module R U] [Module.Finite R U]

private theorem coefficient_embedding_injective : Function.Injective (algebraMap R ℂ) := by
  intro x y h
  apply Subtype.ext
  change ((x : ℝ) : ℂ) = ((y : ℝ) : ℂ) at h
  exact Complex.ofReal_injective h

private def realDualComparison :
    (ℝ ⊗[R] Module.Dual R V) ≃ₗ[ℝ] Module.Dual ℝ (ℝ ⊗[R] V) := by
  letI : Module.FinitePresentation R V := Module.finitePresentation_of_finite R V
  exact (Coefficient.fieldHomBaseChangeEquiv (R := R) (K := ℝ) (V := V) (U := R)).trans
    (LinearEquiv.arrowCongr (LinearEquiv.refl ℝ (ℝ ⊗[R] V))
      (TensorProduct.AlgebraTensorModule.rid R ℝ ℝ))

/-- The actual coefficient dual carries the dual Hodge structure. -/
def coefficientDual (H : CoefficientHodgeStructure R V) :
    CoefficientHodgeStructure R (Module.Dual R V) where
  realHodge := H.realHodge.dual.transport realDualComparison.symm

def dualityTarget (H : CoefficientHodgeStructure R V) (k : ℤ) :=
  (coefficientDual H).tensor (TateComplexLattice.hodge R (-k))

def coefficientProduct {T : Type} [AddCommGroup T] [Module R T] [Module.Finite R T]
    (J : CoefficientHodgeStructure R U) (K : CoefficientHodgeStructure R T) :
    CoefficientHodgeStructure R (U × T) :=
  (CoefficientHodgeCat.productObject R
    { carrier := ModuleCat.of R U, hodge := J }
    { carrier := ModuleCat.of R T, hodge := K }).hodge

/-- The normalized pairing, valued in the ACTUAL coefficient Tate line. -/
def dualityMorphism {H : CoefficientHodgeStructure R V} {k : ℤ} {hk : H.IsWeight k}
    (P : CoefficientPolarization H k hk) : CoefficientHodgeMorphism H (dualityTarget H k) where
  linear := (CoefficientTate.basisEquiv (V := Module.Dual R V) (-k)
    (coefficient_embedding_injective (R := R))).symm.toLinearMap.comp P.form
  preserves := by sorry

/-- A Hodge isomorphism whose forward map is the prescribed normalized
polarization. Both directions preserve the original coefficient structure. -/
structure PolarizationDuality {H : CoefficientHodgeStructure R V} {k : ℤ}
    {hk : H.IsWeight k} (P : CoefficientPolarization H k hk) where
  equivalence : V ≃ₗ[R] (Module.Dual R V ⊗[R] TateComplexLattice.Carrier R (-k))
  forward_eq : equivalence.toLinearMap = (dualityMorphism P).linear
  inverse : CoefficientHodgeMorphism (dualityTarget H k) H
  inverse_eq : inverse.linear = equivalence.symm.toLinearMap

/-- Literal 2.11 on the stated coefficient ring; not asserted. -/
def printed_2_11_statement (H : CoefficientHodgeStructure R V) (k : ℤ)
    (hk : H.IsWeight k) : Prop :=
  ∀ P : CoefficientPolarization H k hk, Nonempty (PolarizationDuality P)

/-- Correct arbitrary-R 2.11: an isomorphism requires a perfect
coefficient pairing, not just nondegeneracy after realification. -/
theorem corollary_2_11_perfect {H : CoefficientHodgeStructure R V}
    {k : ℤ} {hk : H.IsWeight k} (P : CoefficientPolarization H k hk)
    (perfect : Function.Bijective P.form) : Nonempty (PolarizationDuality P) := by
  sorry

theorem corollary_2_11_iff_perfect {H : CoefficientHodgeStructure R V}
    {k : ℤ} {hk : H.IsWeight k} (P : CoefficientPolarization H k hk) :
    Nonempty (PolarizationDuality P) ↔ Function.Bijective P.form := by
  sorry

/-- Pairing against the actual Hodge submodule. Its kernel is W-perp. -/
def orthogonalMorphism {H : CoefficientHodgeStructure R V} {J : CoefficientHodgeStructure R U}
    {k : ℤ} {hk : H.IsWeight k} (P : CoefficientPolarization H k hk)
    (f : CoefficientHodgeMorphism J H) : CoefficientHodgeMorphism H (dualityTarget J k) where
  linear := (CoefficientTate.basisEquiv (V := Module.Dual R U) (-k)
    (coefficient_embedding_injective (R := R))).symm.toLinearMap.comp
      (f.linear.dualMap.comp P.form)
  preserves := by sorry

structure OrthogonalSplitting {H : CoefficientHodgeStructure R V}
    {J : CoefficientHodgeStructure R U} {k : ℤ} {hk : H.IsWeight k}
    (P : CoefficientPolarization H k hk) (hJ : J.IsWeight k)
    (f : CoefficientHodgeMorphism J H) where
  restriction : CoefficientPolarization J k hJ
  restriction_eq : ∀ x y : U, restriction.form x y = P.form (f.linear x) (f.linear y)
  complementWeight : (orthogonalMorphism P f).kernel.IsWeight k
  complement : CoefficientPolarization (orthogonalMorphism P f).kernel k complementWeight
  complement_eq : ∀ x y : LinearMap.ker (orthogonalMorphism P f).linear,
    complement.form x y = P.form x.val y.val
  equivalence : (U × LinearMap.ker (orthogonalMorphism P f).linear) ≃ₗ[R] V
  equivalence_apply : ∀ x, equivalence x = f.linear x.1 + x.2.val
  forward : CoefficientHodgeMorphism (coefficientProduct J (orthogonalMorphism P f).kernel) H
  forward_eq : forward.linear = equivalence.toLinearMap
  inverse : CoefficientHodgeMorphism H (coefficientProduct J (orthogonalMorphism P f).kernel)
  inverse_eq : inverse.linear = equivalence.symm.toLinearMap

def printed_2_12_statement (H : CoefficientHodgeStructure R V)
    (J : CoefficientHodgeStructure R U) (k : ℤ) (hk : H.IsWeight k) (hJ : J.IsWeight k) : Prop :=
  ∀ (P : CoefficientPolarization H k hk) (f : CoefficientHodgeMorphism J H),
    Function.Injective f.linear → Nonempty (OrthogonalSplitting P hJ f)

/-- Correct integral orthogonal splitting when the restricted pairing
is perfect. This is weaker than requiring the whole lattice to be unimodular. -/
theorem corollary_2_12_perfect_restriction {H : CoefficientHodgeStructure R V}
    {J : CoefficientHodgeStructure R U} {k : ℤ} {hk : H.IsWeight k}
    (P : CoefficientPolarization H k hk) (hJ : J.IsWeight k)
    (f : CoefficientHodgeMorphism J H) (injective : Function.Injective f.linear)
    (perfect : Function.Bijective (f.linear.dualMap.comp (LinearMap.comp P.form f.linear))) :
    Nonempty (OrthogonalSplitting P hJ f) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02.IntegralPolarization
