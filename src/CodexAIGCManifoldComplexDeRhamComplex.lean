import CodexAIGCManifoldComplexExteriorDerivative
import CodexAIGCManifoldDeRhamComplex

/-! Native complex and real-underlying cochain complexes of genuine
complex-valued forms, with actual real and imaginary chain maps. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def complexManifoldDeRhamComplex : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℂ (SmoothComplexForm (M := M) I n))
    (fun n => ModuleCat.ofHom (complexExteriorDerivativeLinear I n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro α
      exact complexExteriorDerivative_squared I α)

def realUnderlyingComplexDeRhamComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℝ (SmoothComplexForm (M := M) I n))
    (fun n => ModuleCat.ofHom (complexExteriorDerivativeRealLinear I n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro α
      exact complexExteriorDerivative_squared I α)

@[simp] theorem complexManifoldDeRhamComplex_d (n : ℕ) :
    (complexManifoldDeRhamComplex (M := M) I).d n (n+1) =
      ModuleCat.ofHom (complexExteriorDerivativeLinear I n) := by
  simp [complexManifoldDeRhamComplex,CochainComplex.of.d]

@[simp] theorem realUnderlyingComplexDeRhamComplex_d (n : ℕ) :
    (realUnderlyingComplexDeRhamComplex (M := M) I).d n (n+1) =
      ModuleCat.ofHom (complexExteriorDerivativeRealLinear I n) := by
  simp [realUnderlyingComplexDeRhamComplex,CochainComplex.of.d]

def complexFormRealPartLinear (n : ℕ) :
    SmoothComplexForm (M := M) I n →ₗ[ℝ] SmoothForm (M := M) I n :=
  (LinearMap.fst ℝ _ _).comp (complexFormParts I n)

def complexFormImagPartLinear (n : ℕ) :
    SmoothComplexForm (M := M) I n →ₗ[ℝ] SmoothForm (M := M) I n :=
  (LinearMap.snd ℝ _ _).comp (complexFormParts I n)

def complexFormRealPartChainMap :
    realUnderlyingComplexDeRhamComplex (M := M) I ⟶ manifoldDeRhamComplex (M := M) I :=
  CochainComplex.ofHom
    (fun n => ModuleCat.ofHom (complexFormRealPartLinear I n)) (by
      intro n
      simp only [realUnderlyingComplexDeRhamComplex_d,manifoldDeRhamComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro α
      exact (congrArg Prod.fst (complexExteriorDerivative_parts I α)).symm)

def complexFormImagPartChainMap :
    realUnderlyingComplexDeRhamComplex (M := M) I ⟶ manifoldDeRhamComplex (M := M) I :=
  CochainComplex.ofHom
    (fun n => ModuleCat.ofHom (complexFormImagPartLinear I n)) (by
      intro n
      simp only [realUnderlyingComplexDeRhamComplex_d,manifoldDeRhamComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro α
      exact (congrArg Prod.snd (complexExteriorDerivative_parts I α)).symm)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
