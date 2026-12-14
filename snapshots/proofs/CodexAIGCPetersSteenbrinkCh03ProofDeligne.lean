import CodexAIGCPetersSteenbrinkCh03Complete
import CodexAIGCFieldDeligneProjection
import CodexAIGCFieldDeligneDecomposition

/-! Missing intermediate assertions in the corrected proof of 3.10.
The weight-induction steps in 3.4 are reused directly from
FieldDeligneProjection and linked individually by the proof ledger. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch03.Deligne
open CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_01
variable {K A B C : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ]
  [IsScalarTower K ℝ ℂ]
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup B] [Module K B] [FiniteDimensional K B]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]

def leftWeightGrade (D : Criterion310Data K A B C) (n : ℤ) :
    D.left.weight.Graded n →ₗ[K] D.middleWeight.Graded n :=
  gradedMap (D.left.weight.step n) (D.left.weight.step (n-1))
    (D.middleWeight.step n) (D.middleWeight.step (n-1)) D.f
    (fun x hx => D.f_weight_preserves n ⟨x,hx,rfl⟩)
    (fun x hx => D.f_weight_preserves (n-1) ⟨x,hx,rfl⟩)

def rightWeightGrade (D : Criterion310Data K A B C) (n : ℤ) :
    D.middleWeight.Graded n →ₗ[K] D.right.weight.Graded n :=
  gradedMap (D.middleWeight.step n) (D.middleWeight.step (n-1))
    (D.right.weight.step n) (D.right.weight.step (n-1)) D.g
    (fun x hx => D.g_weight_preserves n ⟨x,hx,rfl⟩)
    (fun x hx => D.g_weight_preserves (n-1) ⟨x,hx,rfl⟩)

theorem p3_10_weight_exact (D : Criterion310Data K A B C) (hs : D.BothStrict) (n : ℤ) :
    Function.Exact (leftWeightGrade D n) (rightWeightGrade D n) ∧
      Function.Injective (leftWeightGrade D n) ∧ Function.Surjective (rightWeightGrade D n) := by sorry

/-- This is precisely where the author's F-intersection-W strictness
is used. Separate strictness of F and W would not justify this step. -/
theorem p3_10_graded_F_strict (D : Criterion310Data K A B C) (hs : D.BothStrict) (n p : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict ((leftWeightGrade D n).baseChange ℂ)
      ((inducedFieldGradedHodge D.left.weight D.left.hodge n).step p)
      ((inducedFieldGradedHodge D.middleWeight D.middleHodge n).step p) ∧
    CodexAIGC.FilteredLinearMap.Strict ((rightWeightGrade D n).baseChange ℂ)
      ((inducedFieldGradedHodge D.middleWeight D.middleHodge n).step p)
      ((inducedFieldGradedHodge D.right.weight D.right.hodge n).step p) := by sorry

/-- The pure-extension argument does not assume that the middle
filtration was already a Hodge structure. -/
theorem p3_10_pure_extension {n : ℤ} (L : FieldPureHodgeStructure K A n)
    (N : FieldPureHodgeStructure K C n)
    (F : DecreasingFiltration ℂ (ℂ ⊗[K] B))
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) (he : Function.Exact f g)
    (hi : Function.Injective f) (hs : Function.Surjective g)
    (hf : L.hodge.Preserves F (f.baseChange ℂ))
    (hg : F.Preserves N.hodge (g.baseChange ℂ))
    (sf : ∀ p, CodexAIGC.FilteredLinearMap.Strict (f.baseChange ℂ) (L.hodge.step p) (F.step p))
    (sg : ∀ p, CodexAIGC.FilteredLinearMap.Strict (g.baseChange ℂ) (F.step p) (N.hodge.step p)) :
    ∃ M : FieldPureHodgeStructure K B n, M.hodge = F := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch03.Deligne
