import CodexAIGCCanonicalRationalization
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Noetherian.Basic

/-! The rational coefficients of 3.36 in the book's real-subring
interface. Both the subring and its literal rationalization are Q. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05

def rationalRealCoefficients : Subring ℝ := (algebraMap ℚ ℝ).range

def rationalRealCoefficientsEquiv : ℚ ≃+* rationalRealCoefficients :=
  RingEquiv.ofBijective (algebraMap ℚ ℝ).rangeRestrict
    ⟨fun _ _ h => (algebraMap ℚ ℝ).injective (congrArg Subtype.val h),
      (algebraMap ℚ ℝ).rangeRestrict_surjective⟩

instance rationalRealCoefficientsNoetherian : IsNoetherianRing rationalRealCoefficients :=
  isNoetherianRing_of_ringEquiv ℚ rationalRealCoefficientsEquiv

private def rationalRealIntAlgEquiv : rationalRealCoefficients ≃ₐ[ℤ] ℚ :=
  { rationalRealCoefficientsEquiv.symm with
    commutes' := fun z => map_intCast rationalRealCoefficientsEquiv.symm z }

def rationalRealRationalizationEquiv :
    CanonicalRationalization.Carrier rationalRealCoefficients ≃ₐ[ℤ] ℚ :=
  (Algebra.TensorProduct.congr rationalRealIntAlgEquiv (AlgEquiv.refl (R := ℤ) (A₁ := ℚ))).trans
    ((Algebra.TensorProduct.lmulEquiv ℤ ℚ).restrictScalars ℤ)

instance rationalRealRationalizationHasField : CanonicalRationalization.HasField rationalRealCoefficients where
  isField := by
    let e := rationalRealRationalizationEquiv
    refine ⟨⟨e.symm 0, e.symm 1, ?_⟩, mul_comm, ?_⟩
    · intro h
      have hc := congrArg e h
      simpa using hc
    · intro a ha
      refine ⟨e.symm ((e a)⁻¹), e.injective ?_⟩
      have he : e a ≠ 0 := fun h => ha (e.injective (by simpa using h))
      simp [map_mul, he]

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05
