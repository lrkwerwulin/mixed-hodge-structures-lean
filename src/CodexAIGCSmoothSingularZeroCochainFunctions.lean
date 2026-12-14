import CodexAIGCSmoothSingularPointIntegration

/-! Actual native smooth zero-simplices identify with points, and the
native coproduct-dual zero cochains identify with all scalar functions.
The zero-integration component is precisely the actual zero-form value. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

lemma smoothSingularZeroSimplex_eq_constant
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 0))) :
    σ = constantSmoothSingularSimplex I 0 (smoothSingularVertex σ 0) := by
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk 0))).injective
  apply ContinuousMap.ext
  intro y
  change (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk 0)) σ.1) y =
    smoothSingularVertex σ 0
  rw [show y = stdSimplex.vertex (S := ℝ) (0 : Fin 1) from Subsingleton.elim _ _]
  rfl

def smoothSingularZeroSimplexEquiv :
    (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 0)) ≃ M where
  toFun σ := smoothSingularVertex σ 0
  invFun := constantSmoothSingularSimplex I 0
  left_inv σ := (smoothSingularZeroSimplex_eq_constant I σ).symm
  right_inv x := constantSmoothSingularSimplex_vertex I 0 x 0

def smoothSingularZeroCochainEquiv :
    Module.Dual ℝ (((smoothSingularSet (M := M) I).chainComplex
      (ModuleCat.of ℝ ℝ)).X 0) ≃ₗ[ℝ] (M → ℝ) where
  toFun φ x := φ (simplexGenerator (smoothSingularSet I) 0
    (constantSmoothSingularSimplex I 0 x))
  invFun f := assignmentCochain (smoothSingularSet I) 0
    (fun σ => f (smoothSingularVertex σ 0))
  left_inv φ := by
    apply simplicialCochain_ext (smoothSingularSet I) 0
    intro σ
    rw [assignmentCochain_generator]
    change φ (simplexGenerator (smoothSingularSet I) 0
      (constantSmoothSingularSimplex I 0 (smoothSingularVertex σ 0))) = _
    rw [←smoothSingularZeroSimplex_eq_constant I σ]
  right_inv f := by
    funext x
    change (assignmentCochain (smoothSingularSet I) 0
      (fun σ => f (smoothSingularVertex σ 0)))
        (simplexGenerator (smoothSingularSet I) 0
          (constantSmoothSingularSimplex I 0 x)) = f x
    rw [assignmentCochain_generator,constantSmoothSingularSimplex_vertex]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma smoothSingularZeroCochainEquiv_vertex
    (φ : Module.Dual ℝ (((smoothSingularSet (M := M) I).chainComplex
      (ModuleCat.of ℝ ℝ)).X 0))
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 0))) :
    smoothSingularZeroCochainEquiv I φ (smoothSingularVertex σ 0) =
      φ (simplexGenerator (smoothSingularSet I) 0 σ) := by
  change φ (simplexGenerator (smoothSingularSet I) 0
    (constantSmoothSingularSimplex I 0 (smoothSingularVertex σ 0))) = _
  rw [←smoothSingularZeroSimplex_eq_constant I σ]

variable [IsManifold I ∞ M]

lemma smoothSingularZeroCochainEquiv_integration (α : SmoothForm (M := M) I 0) :
    smoothSingularZeroCochainEquiv I (zeroIntegrationLinear I α) =
      manifoldZeroFormValue I α := by
  funext x
  change (zeroIntegrationLinear I α) (simplexGenerator (smoothSingularSet I) 0
      (constantSmoothSingularSimplex I 0 x)) = _
  rw [zeroIntegrationCochain_generator,smoothSingularZeroIntegral_constant]

end CodexAIGC.MixedHodge.SmoothSingular
