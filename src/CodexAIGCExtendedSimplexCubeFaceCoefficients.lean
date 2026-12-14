import CodexAIGCCubeFaceSubdomainDifferential

/-! The genuine native simplex-face cube forms have exactly the
deleted-frame boundary coefficients of the original cubical pullback. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

theorem ExtendedSimplex.cubeLowerFace_coefficient {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (i : Fin (n+1))
    (α : SmoothForm (M := M) I n) (x : (s.face i.succ).cubeDomain) :
    (s.face i.succ).cubeForm α x (fun k : Fin n => Pi.single k 1) =
      s.cubeForm α (s.cubeLowerFaceMap i x) (i.removeNth (cubeCoordinateFrame n)) := by
  let h := fun y : (s.face i.succ).cubeDomain =>
    (s.cubeDomain_lowerFace i y).mpr y.2
  have hc := cubeFaceMapOn_pullbackCoefficient (s.face i.succ).cubeDomain
    s.cubeDomain i 0 h (s.cubeForm α) x
  change pullback 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ)
      (s.cubeLowerFaceMap i) (s.cubeLowerFaceMap_contMDiff i) (s.cubeForm α) x
      (fun k : Fin n => Pi.single k 1) = _ at hc
  have hp := s.cubeLowerFace_pullback i α
  change pullback 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ)
    (s.cubeLowerFaceMap i) (s.cubeLowerFaceMap_contMDiff i) (s.cubeForm α) =
      (s.face i.succ).cubeForm α at hp
  rw [hp] at hc
  exact hc

theorem ExtendedSimplex.cubeUpperFace_coefficient {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1))
    (α : SmoothForm (M := M) I n) (x : (s.face 0).cubeDomain) :
    (s.face 0).cubeForm α x (fun k : Fin n => Pi.single k 1) =
      s.cubeForm α (s.cubeUpperFaceMap x) ((0 : Fin (n+1)).removeNth (cubeCoordinateFrame n)) := by
  let h := fun y : (s.face 0).cubeDomain =>
    (s.cubeDomain_upperZeroFace y).mpr y.2
  have hc := cubeFaceMapOn_pullbackCoefficient (s.face 0).cubeDomain
    s.cubeDomain 0 1 h (s.cubeForm α) x
  change pullback 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ)
      s.cubeUpperFaceMap s.cubeUpperFaceMap_contMDiff (s.cubeForm α) x
      (fun k : Fin n => Pi.single k 1) = _ at hc
  rw [s.cubeUpperFace_pullback α] at hc
  exact hc

end CodexAIGC.MixedHodge.SmoothSingular
