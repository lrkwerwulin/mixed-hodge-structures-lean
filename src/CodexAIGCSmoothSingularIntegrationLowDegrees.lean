import CodexAIGCSimplicialCochainLinearLift
import CodexAIGCSmoothSingularCochainComplex
import CodexAIGCSmoothSingularDegreeOneStokes
import CodexAIGCManifoldDeRhamComplex

/-! Actual point and interval integrals define native cochain components in
degrees zero and one. The genuine degree-one Stokes formula proves their
first differential square; higher-degree integration remains separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def zeroIntegrationLinear : SmoothForm (M := M) I 0 →ₗ[ℝ] Module.Dual ℝ
    (((smoothSingularSet (M := M) I).chainComplex (ModuleCat.of ℝ ℝ)).X 0) :=
  simplexCochainLinear (smoothSingularSet (M := M) I) 0
    (fun σ => smoothSingularZeroIntegral σ)

def oneIntegrationLinear : SmoothForm (M := M) I 1 →ₗ[ℝ] Module.Dual ℝ
    (((smoothSingularSet (M := M) I).chainComplex (ModuleCat.of ℝ ℝ)).X 1) :=
  simplexCochainLinear (smoothSingularSet (M := M) I) 1
    (fun σ => smoothSingularOneIntegral σ)

def zeroIntegrationCochain :
    (manifoldDeRhamComplex (M := M) I).X 0 ⟶
      (smoothSingularCochainComplex (M := M) I).X 0 :=
  ModuleCat.ofHom (zeroIntegrationLinear I)

def oneIntegrationCochain :
    (manifoldDeRhamComplex (M := M) I).X 1 ⟶
      (smoothSingularCochainComplex (M := M) I).X 1 :=
  ModuleCat.ofHom (oneIntegrationLinear I)

omit [I.Boundaryless] in
lemma zeroIntegrationCochain_generator
    (α : SmoothForm (M := M) I 0)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 0))) :
    (zeroIntegrationLinear I α)
      (simplexGenerator (smoothSingularSet (M := M) I) 0 σ) =
      smoothSingularZeroIntegral σ α :=
  simplexCochainLinear_generator _ _ _ _ _

omit [I.Boundaryless] in
lemma oneIntegrationCochain_generator
    (α : SmoothForm (M := M) I 1)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 1))) :
    (oneIntegrationLinear I α)
      (simplexGenerator (smoothSingularSet (M := M) I) 1 σ) =
      smoothSingularOneIntegral σ α :=
  simplexCochainLinear_generator _ _ _ _ _

lemma integration_zero_one_comm :
    zeroIntegrationCochain I ≫ (smoothSingularCochainComplex (M := M) I).d 0 1 =
      (manifoldDeRhamComplex (M := M) I).d 0 1 ≫ oneIntegrationCochain I := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  apply simplicialCochain_ext (smoothSingularSet (M := M) I) 1
  intro σ
  change ((((smoothSingularSet (M := M) I).chainComplex
      (ModuleCat.of ℝ ℝ)).d 1 0).hom.dualMap
        (assignmentCochain (smoothSingularSet (M := M) I) 0
          (fun τ => smoothSingularZeroIntegral τ α)))
      (simplexGenerator (smoothSingularSet (M := M) I) 1 σ) =
        simplexCochainLinear (smoothSingularSet (M := M) I) 1
          (fun τ => smoothSingularOneIntegral τ) (exteriorDerivative I α)
            (simplexGenerator (smoothSingularSet (M := M) I) 1 σ)
  rw [assignmentCochain_coboundary,simplexCochainLinear_generator]
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using
    (smoothSingularOneIntegral_exteriorDerivative σ α).symm

end CodexAIGC.MixedHodge.SmoothSingular
