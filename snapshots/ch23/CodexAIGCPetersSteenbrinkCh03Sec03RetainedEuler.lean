import CodexAIGCPetersSteenbrinkCh03Sec03ShortExact
import CodexAIGCPetersSteenbrinkCh03Sec01PureGrothendieck
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Keep the original coefficient Euler class and explicitly compare
it to the field-valued invariant in (III-1) and (III-11). A rational
weight piece cannot itself be used as a finite integral Hodge module. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
open CategoryTheory Sec03_01

/-- Even the simplest rational weight piece is not an object of the
finite integral Hodge category by restriction of scalars alone. -/
theorem rationalWeightPiece_notFiniteIntegral : ¬ Module.Finite ℤ ℚ := by
  intro h
  letI := h
  exact Int.not_isField (isField_of_isIntegral_of_isField
    (R := ℤ) (S := ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ) (Field.toIsField ℚ))

variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]
local notation "L" => CanonicalRationalization.Carrier R
local notation "e" => CanonicalRationalization.identification R

/-- The corrected pure exact category of Corollary 3.9 retains the
original R modules. Its forward map is the actual inclusion map. -/
def retainedPureK0Equiv : SplitPureGrothendieckGroup R ≃+
    RationalizedMixedGrothendieckGroup R L e :=
  AddEquiv.ofBijective (splitPureK0Map R) (corollary_3_9_splitPureK0 R)

def retainedPureEuler (A : GeneralCoefficientMixedHodgeComplex R) (S : Finset ℤ) :
    SplitPureGrothendieckGroup R :=
  (retainedPureK0Equiv R).symm (originalCoefficientEuler A S)

/-- Rationalization and then the actual weight-graded pure class.
This is a map out of the retained-coefficient group, not an identification. -/
def retainedPureRationalization : SplitPureGrothendieckGroup R →+
    CoefficientPureGrothendieckGroup L :=
  (RationalizedMixedGrothendieckGroup.pureClassHom R L e).comp (splitPureK0Map R)

theorem originalEuler_fieldShadow (A : GeneralCoefficientMixedHodgeComplex R) (S : Finset ℤ) :
    RationalizedMixedGrothendieckGroup.pureClassHom R L e (originalCoefficientEuler A S) =
      cohomologyHodgeEuler R A S := by
  classical
  simp only [originalCoefficientEuler, cohomologyHodgeEuler, map_sum, map_zsmul,
    RationalizedMixedGrothendieckGroup.pureClassHom_objectClass]
  rfl

/-- Remark 3.17 in the corrected original-R pure Grothendieck group. -/
theorem remark_3_17_retainedPureEuler {A B D : GeneralCoefficientMixedHodgeComplex R}
    {i : A ⟶ B} {p : B ⟶ D} (s : MixedComplexShortExact i p) (S : Finset ℤ)
    (ha : ∀ n ∉ S, Subsingleton (A.source.complex.homology n))
    (hb : ∀ n ∉ S, Subsingleton (B.source.complex.homology n))
    (hd : ∀ n ∉ S, Subsingleton (D.source.complex.homology n)) :
    retainedPureEuler R B S = retainedPureEuler R A S + retainedPureEuler R D S := by
  unfold retainedPureEuler
  rw [remark_3_17_originalEuler s S ha hb hd, map_add]

/-- Formula (III-11), with the coefficient change visible: the
retained pure Euler class has the stated weight-graded field invariant. -/
theorem theorem_3_18_II_vi_retainedPureEuler (A : GeneralCoefficientMixedHodgeComplex R)
    (gradedSupport : Finset (ℤ × ℤ)) (cohomSupport : Finset ℤ)
    (hW : ∀ m n, (m,n) ∉ gradedSupport →
      Subsingleton ((A.rationalized.graded m).complex.homology n))
    (hH : ∀ n ∉ cohomSupport, Subsingleton (A.source.complex.homology n)) :
    retainedPureRationalization R (retainedPureEuler R A cohomSupport) =
      gradedHodgeEuler R A gradedSupport := by
  change RationalizedMixedGrothendieckGroup.pureClassHom R L e
    ((retainedPureK0Equiv R) ((retainedPureK0Equiv R).symm
      (originalCoefficientEuler A cohomSupport))) = _
  rw [AddEquiv.apply_symm_apply, originalEuler_fieldShadow]
  exact (theorem_3_18_II_vi_K0 R A gradedSupport cohomSupport hW hH).symm

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
