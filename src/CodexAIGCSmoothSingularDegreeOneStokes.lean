import CodexAIGCSmoothSingularOneIntegralDescent

/-! The actual degree-one Stokes identity uses the native singular face
maps. The zeroth face is the terminal vertex and the first face is the
initial vertex, with the genuine alternating boundary signs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Simplicial
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

def smoothSingularVertex {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (i : Fin (n+1)) : M :=
  TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk n)) σ.1
    (stdSimplex.vertex (S := ℝ) i)

def smoothSingularZeroIntegral
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 0))) :
    SmoothForm (M := M) I 0 →ₗ[ℝ] ℝ := zeroFormPointIntegral I (smoothSingularVertex σ 0)

omit [I.Boundaryless] in
theorem smoothSingularZeroIntegral_extension
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 0)))
    (s : ExtendedSimplex (M := M) I 0) (hs : s.singularSimplex I = σ.1) :
    smoothSingularZeroIntegral σ = s.zeroIntegral := by
  unfold smoothSingularZeroIntegral smoothSingularVertex ExtendedSimplex.zeroIntegral
  rw [←hs,s.singularSimplex_continuous I]

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem smoothSingularVertex_delta_zero
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 1))) :
    smoothSingularVertex ((smoothSingularSet (M := M) I).δ (0 : Fin 2) σ) 0 =
      smoothSingularVertex σ 1 := by
  change TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk 0))
    ((TopCat.toSSet.obj (TopCat.of M)).δ (0 : Fin 2) σ.1)
      (stdSimplex.vertex (S := ℝ) (0 : Fin 1)) = _
  rw [TopCat.toSSetObjEquiv_δ_apply,stdSimplex.map_vertex]
  rfl

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem smoothSingularVertex_delta_one
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 1))) :
    smoothSingularVertex ((smoothSingularSet (M := M) I).δ (1 : Fin 2) σ) 0 =
      smoothSingularVertex σ 0 := by
  change TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk 0))
    ((TopCat.toSSet.obj (TopCat.of M)).δ (1 : Fin 2) σ.1)
      (stdSimplex.vertex (S := ℝ) (0 : Fin 1)) = _
  rw [TopCat.toSSetObjEquiv_δ_apply,stdSimplex.map_vertex]
  rfl

theorem smoothSingularOneIntegral_exteriorDerivative
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 1)))
    (α : SmoothForm (M := M) I 0) :
    smoothSingularOneIntegral σ (exteriorDerivative I α) =
      smoothSingularZeroIntegral ((smoothSingularSet (M := M) I).δ (0 : Fin 2) σ) α -
      smoothSingularZeroIntegral ((smoothSingularSet (M := M) I).δ (1 : Fin 2) σ) α := by
  let s := chosenOneSimplexExtension σ
  rw [smoothSingularOneIntegral_extension σ s (chosenOneSimplexExtension_spec σ)]
  rw [s.oneIntegral_exact]
  have h : s.continuousSimplex I =
      TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk 1)) σ.1 := by
    rw [←chosenOneSimplexExtension_spec σ]
    exact (s.singularSimplex_continuous I).symm
  rw [h]
  change manifoldZeroFormValue I α (smoothSingularVertex σ 1) -
      manifoldZeroFormValue I α (smoothSingularVertex σ 0) =
    manifoldZeroFormValue I α
        (smoothSingularVertex ((smoothSingularSet (M := M) I).δ (0 : Fin 2) σ) 0) -
      manifoldZeroFormValue I α
        (smoothSingularVertex ((smoothSingularSet (M := M) I).δ (1 : Fin 2) σ) 0)
  rw [smoothSingularVertex_delta_zero,smoothSingularVertex_delta_one]

end CodexAIGC.MixedHodge.SmoothSingular
