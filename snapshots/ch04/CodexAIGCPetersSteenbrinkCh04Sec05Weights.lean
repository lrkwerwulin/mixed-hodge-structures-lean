import CodexAIGCPetersSteenbrinkCh04Sec05Invariance

/-! IV.5.2, including the extension in Remark 4.21 to arbitrary smooth
compactifications: no SNC hypothesis is silently retained there. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

theorem proposition_4_20_lower (U : SmoothVariety) (k m : ℤ) (hm : m<k) :
    (varietyMHS U k).weight.step m = ⊥ := by sorry

theorem proposition_4_20_lowest {U : SmoothVariety} (C : GoodCompactification U) (k : ℤ) :
    (varietyMHS U k).weight.step k =
      LinearMap.range (ordinaryContinuousPullback ℚ C.openEmbedding.analyticMap k).hom := by sorry

theorem proposition_4_20_hodge_numbers (U : SmoothVariety) (k : ℕ) (p q : ℤ)
    (h : (k : ℤ)<p ∨ (k : ℤ)<q ∨ p+q<(k : ℤ)) :
    (varietyMHS U k).hodgeNumber p q = 0 := by sorry

/-- Consequence of the exact triangular Hodge-number range. -/
theorem smoothVariety_weight_upper (U : SmoothVariety) (k : ℕ) :
    (varietyMHS U k).weight.step (2*(k : ℤ)) = ⊤ := by sorry

theorem smoothVariety_hodge_effective (U : SmoothVariety) (k : ℕ) (p q : ℤ)
    (h : p<0 ∨ q<0) : (varietyMHS U k).hodgeNumber p q=0 := by sorry

/-- Remark 4.21: this statement is asserted without requiring normal crossings. -/
theorem remark_4_21 {U : SmoothVariety} (C : SmoothCompactification U) (k : ℤ) :
    (varietyMHS U k).weight.step k =
      LinearMap.range (ordinaryContinuousPullback ℚ C.inclusion.analyticMap k).hom := by sorry

/-- Corollary 4.22, equality of the actual two images in H^k(Y;Q). -/
theorem corollary_4_22 (Y : ProjectiveVariety) (V : SmoothVariety)
    (f : VarietyMorphism Y.variety V) (C : SmoothCompactification V) (k : ℤ) :
    LinearMap.range (ordinaryContinuousPullback ℚ f.analyticMap k).hom =
      LinearMap.range
        (ordinaryContinuousPullback ℚ (f.compose C.inclusion).analyticMap k).hom := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
