import CodexAIGCNativeGodementStalkContractionNaturality
import CodexAIGCNativeGodementSignedStalkTotalContraction

/-! Actual: the genuine horizontal cancellation and vertical
sign-square identities needed for the stalk total contraction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma signedStalkContraction_horizontal_cancel (x : X)
    {A B : SheafCategory R X} (f : A ⟶ B) (i j : ℤ) :
    (ComplexShape.up ℤ).ε (i+1) •
        ((integerStalkResolutionMap R X x f).f j ≫
          (integerStalkResolutionContraction R X x B).hom j (j-1)) +
      (ComplexShape.up ℤ).ε i •
        ((integerStalkResolutionContraction R X x A).hom j (j-1) ≫
          (integerStalkResolutionMap R X x f).f (j-1)) = 0 := by
  rw [integerStalkResolutionHomotopyComponent_naturality,
    ComplexShape.ε_succ (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel i (i+1) by simp)]
  simp only [Units.neg_smul, neg_add_cancel]

lemma signedStalkContraction_vertical_sign_square (x : X)
    (A : SheafCategory R X) (i j k : ℤ) :
    (ComplexShape.up ℤ).ε i •
      ((ComplexShape.up ℤ).ε i •
        (integerStalkResolutionContraction R X x A).hom j k) =
      (integerStalkResolutionContraction R X x A).hom j k := by
  rw [smul_smul, Int.units_mul_self, one_smul]

end CodexAIGC.MixedHodge.NativeGodement




