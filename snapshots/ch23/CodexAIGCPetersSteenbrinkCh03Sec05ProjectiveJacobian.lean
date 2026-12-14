import CodexAIGCPetersSteenbrinkCh03Sec05ExamplesStatements
import CodexAIGCPetersSteenbrinkCh03Sec04KahlerPairs
import CodexAIGCPetersSteenbrinkCh03Sec03EulerStatements
import CodexAIGCPetersSteenbrinkCh04Sec05Geometry

/-! Example 3.34(3) on the actual original-coefficient projective
Betti cohomology module, including the integral torsion. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05

open CategoryTheory Ch04 Ch02 NativeModuleSheaves

variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]

theorem exists_projectiveKahlerForm (X : ProjectiveVariety) :
    Nonempty (KahlerForm X.variety.analytic) := by
  sorry

def projectiveMixedSheafComplex (X : ProjectiveVariety) :
    NativeGeneralSheafMixedHodgeComplex R X.variety.analytic.space := by
  letI := projectiveVariety_compact X
  exact Sec03_04.Sheaves.kahlerMixedSheafComplex R X.variety.analytic
    (Classical.choice (exists_projectiveKahlerForm X))

def projectiveBettiMHS (X : ProjectiveVariety) (k : ℤ) : MHSCat.{0} R := by
  let A := projectiveMixedSheafComplex R X
  let S := Classical.choice (Sec03_03.theorem_3_18_III_sheaf R X.variety.analytic.space)
  letI : Module.Finite R (ordinaryCohomology R X.variety.analytic.space k) := A.cohomology_finite k
  exact {
    carrier := ordinaryCohomology R X.variety.analytic.space k
    hodge := S.object A k }

theorem projectiveBettiMHS_pure (X : ProjectiveVariety) (k : ℤ) :
    PureWeight R (projectiveBettiMHS R X k) k := by
  sorry

/-- Since the quotient uses the image of the lattice in complex
cohomology, the statement requires no torsion-free hypothesis on
the original Betti group. -/
theorem example_3_34_3_projective (hR : IntegralCoeff R)
    (X : ProjectiveVariety) (k d : ℤ) (hkd : k < 2*d) :
    let U := canonicalTateZero R
    let H := projectiveBettiMHS R X k
    Nonempty (YonedaExt R U.object (tateTwistObject R H d) 1 ≃+ Jacobian R H d) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_05
