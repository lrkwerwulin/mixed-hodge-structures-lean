import CodexAIGCSmoothSingularIntegrationLowDegrees

/-! Every point gives an actual constant smooth simplex. Point integration
detects zero forms, so the native degree-zero integration component is
injective. This does not assert a singular-cohomology comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms NativeSingularCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def constantExtendedSimplex (n : ℕ) (x : M) : ExtendedSimplex (M := M) I n where
  neighborhood := ⊤
  contains := by intro y; trivial
  extension := fun _ => x
  smooth := contMDiff_const

def constantSmoothSingularSimplex (n : ℕ) (x : M) :
    (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)) :=
  (constantExtendedSimplex I n x).smoothSimplex

lemma constantSmoothSingularSimplex_vertex (n : ℕ) (x : M) (i : Fin (n+1)) :
    smoothSingularVertex (constantSmoothSingularSimplex I n x) i = x := by
  unfold smoothSingularVertex constantSmoothSingularSimplex ExtendedSimplex.smoothSimplex
  rw [ExtendedSimplex.singularSimplex_continuous]
  rfl

variable [IsManifold I ∞ M]

lemma smoothSingularZeroIntegral_constant (x : M) (α : SmoothForm (M := M) I 0) :
    smoothSingularZeroIntegral (constantSmoothSingularSimplex I 0 x) α =
      manifoldZeroFormValue I α x := by
  unfold smoothSingularZeroIntegral
  rw [constantSmoothSingularSimplex_vertex]
  rfl

lemma zeroIntegrationLinear_injective : Function.Injective (zeroIntegrationLinear (M := M) I) := by
  intro α β h
  apply manifoldZeroFormValue_injective I
  funext x
  have hx := congrArg
    (fun φ : Module.Dual ℝ (((smoothSingularSet (M := M) I).chainComplex
        (ModuleCat.of ℝ ℝ)).X 0) =>
      φ (simplexGenerator (smoothSingularSet I) 0 (constantSmoothSingularSimplex I 0 x))) h
  rw [zeroIntegrationCochain_generator I α (constantSmoothSingularSimplex I 0 x),
    zeroIntegrationCochain_generator I β (constantSmoothSingularSimplex I 0 x),
    smoothSingularZeroIntegral_constant,smoothSingularZeroIntegral_constant] at hx
  exact hx

variable [I.Boundaryless]

instance zeroIntegrationCochain_mono : Mono (zeroIntegrationCochain (M := M) I) :=
  (ModuleCat.mono_iff_injective _).mpr (zeroIntegrationLinear_injective I)

end CodexAIGC.MixedHodge.SmoothSingular
