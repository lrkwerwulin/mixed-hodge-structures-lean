import CodexAIGCNormalizedEulerSupportHelpers

/-! Actual integer-degree signs and the E1 d1 index translation. -/
namespace CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
 theorem eulerSign_add_one (n : ℤ) : eulerSign (n+1) = -eulerSign n := by
  unfold eulerSign
  by_cases h : Even n <;> simp [h]

 def eOneNextIndex : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun i := (i.1-1,i.2+1)
  invFun i := (i.1+1,i.2-1)
  left_inv := by rintro ⟨a,n⟩; apply Prod.ext <;> dsimp <;> omega
  right_inv := by rintro ⟨a,n⟩; apply Prod.ext <;> dsimp <;> omega

end CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
