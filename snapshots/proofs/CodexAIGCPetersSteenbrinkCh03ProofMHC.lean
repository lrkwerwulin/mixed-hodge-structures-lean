import CodexAIGCPetersSteenbrinkCh03Complete
import CodexAIGCGeneralMixedETwoPure

/-! The missing Euler-page assertions in the proof of 3.18.
E1 and E2 are not identified term by term: the d1 Euler cancellation
is stated separately from E2 degeneration and the weight reindexing. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch03.MHC
open CategoryTheory
open CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]
local notation "L" => CanonicalRationalization.Carrier R

def eOneObject (H : GeneralCoefficientMixedHodgeComplex R) (a n : ℤ) :
    CoefficientHodgeCat L := by
  letI := H.eOne_field_finite a n
  exact ⟨ModuleCat.of L (H.rationalized.weighted.SpectralPage 1 a n), H.eOneHodge a n⟩

def eTwoObject (H : GeneralCoefficientMixedHodgeComplex R) (a n : ℤ) :
    CoefficientHodgeCat L := by
  letI := H.eTwo_field_finite a n
  exact ⟨ModuleCat.of L (H.rationalized.weighted.SpectralPage 2 a n), H.eTwoHodge a n⟩

def cohomologyWeightObject (H : GeneralCoefficientMixedHodgeComplex R) (m n : ℤ) :
    CoefficientHodgeCat L := by
  letI := H.cohomology_finite n
  let M := (H.cohomologyMixed n).fieldHodge
  exact ⟨ModuleCat.of L (M.weight.Graded m), M.graded m⟩

def pageSupport (H : GeneralCoefficientMixedHodgeComplex R) (r : ℕ)
    (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ a n, (a,n) ∉ S → Subsingleton (H.rationalized.weighted.SpectralPage r a n)

def eOneEuler (H : GeneralCoefficientMixedHodgeComplex R) (S : Finset (ℤ × ℤ)) :
    CoefficientPureGrothendieckGroup L :=
  ∑ x ∈ S, (if Even x.2 then (1 : ℤ) else -1) •
    CoefficientPureGrothendieckGroup.objectClass L (eOneObject R H x.1 x.2)

def eTwoEuler (H : GeneralCoefficientMixedHodgeComplex R) (S : Finset (ℤ × ℤ)) :
    CoefficientPureGrothendieckGroup L :=
  ∑ x ∈ S, (if Even x.2 then (1 : ℤ) else -1) •
    CoefficientPureGrothendieckGroup.objectClass L (eTwoObject R H x.1 x.2)

theorem p3_18_E1_euler (H : GeneralCoefficientMixedHodgeComplex R)
    (S : Finset (ℤ × ℤ)) : eOneEuler R H S = gradedHodgeEuler R H S := by sorry

/-- Alternating classes cancel along d1. This is the missing
justification for the E1-to-E2 equality in the printed Euler calculation. -/
theorem p3_18_d1_euler (H : GeneralCoefficientMixedHodgeComplex R)
    (S T : Finset (ℤ × ℤ)) (hS : pageSupport R H 1 S) (hT : pageSupport R H 2 T) :
    eOneEuler R H S = eTwoEuler R H T := by sorry

theorem p3_18_E2_weight_class (H : GeneralCoefficientMixedHodgeComplex R) (a n : ℤ) :
    CoefficientPureGrothendieckGroup.objectClass L (eTwoObject R H a n) =
      CoefficientPureGrothendieckGroup.objectClass L (cohomologyWeightObject R H (a+n) n) := by sorry

theorem p3_18_weight_reindex (H : GeneralCoefficientMixedHodgeComplex R) (S : Finset (ℤ × ℤ)) :
    (∑ x ∈ S, (if Even x.2 then (1 : ℤ) else -1) •
      CoefficientPureGrothendieckGroup.objectClass L (cohomologyWeightObject R H (x.1+x.2) x.2)) =
      ∑ x ∈ S.image (fun x => (x.1+x.2,x.2)), (if Even x.2 then (1 : ℤ) else -1) •
        CoefficientPureGrothendieckGroup.objectClass L (cohomologyWeightObject R H x.1 x.2) := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch03.MHC
