import CodexAIGCExtendedSimplexCubeNeighborhoodStokes

/-! The sole noncollapsed upper cubical face is the genuine zeroth
simplex face, including the zero-dimensional face domain. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

def ExtendedSimplex.cubeUpperFaceMap {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) :
    (s.face 0).cubeDomain → s.cubeDomain :=
  fun x => ⟨(0 : Fin (n+1)).insertNth (α := fun _ => ℝ) 1 x,
    (s.cubeDomain_upperZeroFace x).mpr x.2⟩

theorem ExtendedSimplex.cubeUpperFaceMap_contMDiff {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) :
    ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ) ∞ s.cubeUpperFaceMap := by
  apply (ContMDiff.subtypeVal_comp_iff s.cubeDomain _).mp
  exact (cubeFaceInsert_contDiff_general n 0 1).contMDiff.comp contMDiff_subtype_val

theorem ExtendedSimplex.cubeUpperFace_extensionSquare {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) :
    s.cubeExtension ∘ s.cubeUpperFaceMap = (s.face 0).cubeExtension := by
  funext x
  exact s.cubeExtension_upperZeroFace x ((s.cubeDomain_upperZeroFace x).mpr x.2)

theorem ExtendedSimplex.cubeUpperFace_pullback {n k : ℕ}
    [IsManifold I ∞ M] [I.Boundaryless]
    (s : ExtendedSimplex (M := M) I (n+1)) (α : SmoothForm (M := M) I k) :
    pullback 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ)
      s.cubeUpperFaceMap s.cubeUpperFaceMap_contMDiff (s.cubeForm α) =
      (s.face 0).cubeForm α := by
  change pullback _ _ _ _ (pullback _ _ _ _ α) = pullback _ _ _ _ α
  rw [←pullback_comp]
  simp only [s.cubeUpperFace_extensionSquare]

end CodexAIGC.MixedHodge.SmoothSingular
