import CodexAIGCExtendedSimplexCubeFaceCoefficients
import CodexAIGCExtendedSimplexCubicalIntegral

/-! Noncollapsed cubical boundary integrals are the actual integrals
of the native simplex face pullbacks, including zero-dimensional faces. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace Set MeasureTheory BoxIntegral
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

theorem ExtendedSimplex.cubeLowerFace_extensionCoefficient {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (i : Fin (n+1))
    (α : SmoothForm (M := M) I n) (x : Fin n → ℝ)
    (hx : ∀ j, x j ∈ Icc (0:ℝ) 1) :
    cubeDeletedCoefficient (modelNativeFormExtension s.cubeDomain n (s.cubeForm α)) i
      (i.insertNth 0 x) =
    modelNativeFormExtension (s.face i.succ).cubeDomain n ((s.face i.succ).cubeForm α) x
      (fun k : Fin n => Pi.single k 1) := by
  let y : (s.face i.succ).cubeDomain := ⟨x,(s.face i.succ).unitCube_mem_cubeDomain x hx⟩
  have hp := s.cubeLowerFace_coefficient i α y
  unfold cubeDeletedCoefficient
  rw [show modelNativeFormExtension s.cubeDomain n (s.cubeForm α) (i.insertNth 0 x) =
      s.cubeForm α (s.cubeLowerFaceMap i y) from
        modelNativeFormExtension_apply _ _ _ (s.cubeLowerFaceMap i y)]
  rw [show modelNativeFormExtension (s.face i.succ).cubeDomain n
      ((s.face i.succ).cubeForm α) x = (s.face i.succ).cubeForm α y from
        modelNativeFormExtension_apply _ _ _ y]
  exact hp.symm

theorem ExtendedSimplex.cubeUpperFace_extensionCoefficient {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1))
    (α : SmoothForm (M := M) I n) (x : Fin n → ℝ)
    (hx : ∀ j, x j ∈ Icc (0:ℝ) 1) :
    cubeDeletedCoefficient (modelNativeFormExtension s.cubeDomain n (s.cubeForm α)) 0
      ((0 : Fin (n+1)).insertNth 1 x) =
    modelNativeFormExtension (s.face 0).cubeDomain n ((s.face 0).cubeForm α) x
      (fun k : Fin n => Pi.single k 1) := by
  let y : (s.face 0).cubeDomain := ⟨x,(s.face 0).unitCube_mem_cubeDomain x hx⟩
  have hp := s.cubeUpperFace_coefficient α y
  unfold cubeDeletedCoefficient
  rw [show modelNativeFormExtension s.cubeDomain n (s.cubeForm α)
      ((0 : Fin (n+1)).insertNth 1 x) = s.cubeForm α (s.cubeUpperFaceMap y) from
        modelNativeFormExtension_apply _ _ _ (s.cubeUpperFaceMap y)]
  rw [show modelNativeFormExtension (s.face 0).cubeDomain n
      ((s.face 0).cubeForm α) x = (s.face 0).cubeForm α y from
        modelNativeFormExtension_apply _ _ _ y]
  exact hp.symm

theorem ExtendedSimplex.cubeLowerFace_integral {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (i : Fin (n+1))
    (α : SmoothForm (M := M) I n) :
    (∫ x in (unitCubeBox n : Set (Fin n → ℝ)),
      cubeDeletedCoefficient (modelNativeFormExtension s.cubeDomain n (s.cubeForm α)) i
        (i.insertNth 0 x)) = (s.face i.succ).cubeIntegral α := by
  unfold ExtendedSimplex.cubeIntegral
  apply setIntegral_congr_fun (Box.measurableSet_coe _)
  intro x hx
  apply s.cubeLowerFace_extensionCoefficient i α x
  have h := (unitCubeBox n).coe_subset_Icc hx
  exact fun j => ⟨h.1 j,h.2 j⟩

theorem ExtendedSimplex.cubeUpperFace_integral {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (α : SmoothForm (M := M) I n) :
    (∫ x in (unitCubeBox n : Set (Fin n → ℝ)),
      cubeDeletedCoefficient (modelNativeFormExtension s.cubeDomain n (s.cubeForm α)) 0
        ((0 : Fin (n+1)).insertNth 1 x)) = (s.face 0).cubeIntegral α := by
  unfold ExtendedSimplex.cubeIntegral
  apply setIntegral_congr_fun (Box.measurableSet_coe _)
  intro x hx
  apply s.cubeUpperFace_extensionCoefficient α x
  have h := (unitCubeBox n).coe_subset_Icc hx
  exact fun j => ⟨h.1 j,h.2 j⟩

end CodexAIGC.MixedHodge.SmoothSingular
