import CodexAIGCUnitCubeBochnerNormalization
import CodexAIGCExtendedSimplexCubeNeighborhoodStokes
import CodexAIGCSmoothSingularZeroIntegration

/-! A genuine Bochner integral for every extended smooth simplex. Its
degree-zero value is proved to be the actual point integral. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open Set MeasureTheory
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

def ExtendedSimplex.cubeIntegral {n : ℕ} (s : ExtendedSimplex (M := M) I n)
    (α : SmoothForm (M := M) I n) : ℝ :=
  ∫ x in (unitCubeBox n : Set (Fin n → ℝ)),
    modelNativeFormExtension s.cubeDomain n (s.cubeForm α) x
      (fun i : Fin n => Pi.single i 1)

omit [IsManifold I ∞ M] [I.Boundaryless] in
lemma cubeSimplexPolynomial_zero_vertex (x : Fin 0 → ℝ) :
    cubeSimplexPolynomial 0 x =
      ((stdSimplex.vertex (S := ℝ) (0 : Fin 1)) : Fin 1 → ℝ) := by
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨cubeSimplexPolynomial 0 x,cubeSimplexPolynomial_mem 0 x
      (fun i => Fin.elim0 i)⟩ : stdSimplex ℝ (Fin 1))
    (stdSimplex.vertex (S := ℝ) (0 : Fin 1)))

omit [I.Boundaryless] in
lemma ExtendedSimplex.cubeIntegral_zero (s : ExtendedSimplex (M := M) I 0)
    (α : SmoothForm (M := M) I 0) : s.cubeIntegral α = s.zeroIntegral α := by
  rw [ExtendedSimplex.cubeIntegral,unitCubeBox_zero_integral]
  have hx : (0 : Fin 0 → ℝ) ∈ s.cubeDomain :=
    s.unitCube_mem_cubeDomain 0 (fun i => Fin.elim0 i)
  rw [show modelNativeFormExtension s.cubeDomain 0 (s.cubeForm α) 0 =
      s.cubeForm α ⟨0,hx⟩ from modelNativeFormExtension_apply _ _ _ ⟨0,hx⟩]
  have hp : s.cubeExtension ⟨0,hx⟩ =
      s.continuousSimplex I (stdSimplex.vertex (S := ℝ) (0 : Fin 1)) := by
    change s.extension ⟨cubeSimplexPolynomial 0 0,hx⟩ =
      s.extension ⟨stdSimplex.vertex (S := ℝ) (0 : Fin 1),_⟩
    apply congrArg s.extension
    apply Subtype.ext
    exact cubeSimplexPolynomial_zero_vertex 0
  change α (s.cubeExtension ⟨0,hx⟩) _ =
    α (s.continuousSimplex I (stdSimplex.vertex (S := ℝ) (0 : Fin 1))) _
  rw [hp]
  exact congrArg (α _) (Subsingleton.elim _ _)

end CodexAIGC.MixedHodge.SmoothSingular
