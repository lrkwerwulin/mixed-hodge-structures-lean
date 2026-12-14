import CodexAIGCManifoldComplexFormModule
import CodexAIGCManifoldExteriorDerivativeLaws

/-! The actual complex-valued exterior derivative is reconstructed from
the genuine real and imaginary smooth sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def complexExteriorDerivativeRealLinear (n : ℕ) :
    SmoothComplexForm (M := M) I n →ₗ[ℝ] SmoothComplexForm (M := M) I (n+1) :=
  (complexFormFromParts I (n+1)).comp
    (((exteriorDerivativeLinear I n).prodMap (exteriorDerivativeLinear I n)).comp
      (complexFormParts I n))

def complexExteriorDerivative {n : ℕ} (α : SmoothComplexForm (M := M) I n) :
    SmoothComplexForm (M := M) I (n+1) := complexExteriorDerivativeRealLinear I n α

theorem complexExteriorDerivative_parts {n : ℕ} (α : SmoothComplexForm (M := M) I n) :
    complexFormParts I (n+1) (complexExteriorDerivative I α) =
      (exteriorDerivative I (complexFormParts I n α).1,
       exteriorDerivative I (complexFormParts I n α).2) :=
  complexFormParts_fromParts I _

theorem complexExteriorDerivative_smul {n : ℕ} (c : ℂ)
    (α : SmoothComplexForm (M := M) I n) :
    complexExteriorDerivative I (c • α) = c • complexExteriorDerivative I α := by
  apply (complexFormPartsEquiv I (n+1)).injective
  change complexFormParts I (n+1) _ = complexFormParts I (n+1) _
  rw [complexExteriorDerivative_parts,complexFormParts_smul,complexFormParts_smul,
    complexExteriorDerivative_parts]
  apply Prod.ext
  · exact (exteriorDerivativeLinear I n).map_sub _ _ |>.trans
      (congrArg₂ (fun a b => a-b)
        ((exteriorDerivativeLinear I n).map_smul c.re _)
        ((exteriorDerivativeLinear I n).map_smul c.im _))
  · exact (exteriorDerivativeLinear I n).map_add _ _ |>.trans
      (congrArg₂ (fun a b => a+b)
        ((exteriorDerivativeLinear I n).map_smul c.re _)
        ((exteriorDerivativeLinear I n).map_smul c.im _))

def complexExteriorDerivativeLinear (n : ℕ) :
    SmoothComplexForm (M := M) I n →ₗ[ℂ] SmoothComplexForm (M := M) I (n+1) where
  toFun := complexExteriorDerivative I
  map_add' := (complexExteriorDerivativeRealLinear I n).map_add
  map_smul' := complexExteriorDerivative_smul I

theorem complexExteriorDerivative_squared {n : ℕ}
    (α : SmoothComplexForm (M := M) I n) :
    complexExteriorDerivative I (complexExteriorDerivative I α) = 0 := by
  apply (complexFormPartsEquiv I (n+2)).injective
  change complexFormParts I (n+2) _ = complexFormParts I (n+2) 0
  rw [complexExteriorDerivative_parts,complexExteriorDerivative_parts,map_zero]
  apply Prod.ext
  · exact exteriorDerivative_squared I _
  · exact exteriorDerivative_squared I _

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
