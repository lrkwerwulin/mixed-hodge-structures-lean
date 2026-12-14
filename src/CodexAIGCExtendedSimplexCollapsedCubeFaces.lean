import CodexAIGCModelOpenSmoothMapDifferential
import CodexAIGCExtendedSimplexCubeFaceIntegrals

/-! Higher upper cubical faces vanish in genuine native pullback forms:
their zero column is derived from the polynomial parametrization. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace Set MeasureTheory
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem ExtendedSimplex.cubeParameterMap_mfderiv {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (x : s.cubeDomain) :
    mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ) s.cubeParameterMap x =
      fderiv ℝ (cubeSimplexPolynomial n) x := by
  exact modelOpenSmoothMap_mfderiv s.cubeDomain s.neighborhood
    (cubeSimplexPolynomial n) (cubeSimplexPolynomial_contDiff n) (fun y => y.2) x

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem ExtendedSimplex.cubeExtension_zeroColumn {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+2)) (y : s.cubeDomain)
    (i : Fin (n+2)) (hi : (0 : Fin (n+2)) < i) (hyi : (y : Fin (n+2) → ℝ) i = 1) :
    mfderiv 𝓘(ℝ,Fin (n+2) → ℝ) I s.cubeExtension y (Pi.single 0 1) = 0 := by
  have hc := mfderiv_comp y (s.smooth.mdifferentiableAt (by simp))
    (s.cubeParameterMap_contMDiff.mdifferentiableAt (by simp))
  change mfderiv _ _ (s.extension ∘ s.cubeParameterMap) y (Pi.single 0 1) = 0
  rw [hc]
  change mfderiv _ _ s.extension (s.cubeParameterMap y)
    (mfderiv _ _ s.cubeParameterMap y (Pi.single 0 1)) = 0
  have hz : mfderiv 𝓘(ℝ,Fin (n+2) → ℝ) 𝓘(ℝ,Fin (n+3) → ℝ)
      s.cubeParameterMap y (Pi.single 0 1) = 0 := by
    have he := congrArg (fun L => L (Pi.single 0 1)) (s.cubeParameterMap_mfderiv y)
    exact he.trans (cubeSimplexPolynomial_fderiv_zero_of_one (n+1) y i hi hyi)
  rw [hz, map_zero]

omit [I.Boundaryless] in
theorem ExtendedSimplex.cubeForm_higherUpper_zero {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+2)) (α : SmoothForm (M := M) I (n+1))
    (y : s.cubeDomain) (i : Fin (n+2)) (hi : (0 : Fin (n+2)) < i)
    (hyi : (y : Fin (n+2) → ℝ) i = 1) :
    s.cubeForm α y (i.removeNth (cubeCoordinateFrame (n+1))) = 0 := by
  change α (s.cubeExtension y)
    (fun k => mfderiv _ _ s.cubeExtension y
      (i.removeNth (cubeCoordinateFrame (n+1)) k)) = 0
  apply ContinuousAlternatingMap.map_coord_zero _ 0
  change mfderiv _ _ s.cubeExtension y
    (Pi.single (i.succAbove (0 : Fin (n+1))) 1) = 0
  rw [Fin.succAbove_ne_zero_zero (ne_of_gt hi)]
  exact s.cubeExtension_zeroColumn y i hi hyi

omit [I.Boundaryless] in
theorem ExtendedSimplex.cubeHigherUpper_extensionCoefficient_zero {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+2)) (α : SmoothForm (M := M) I (n+1))
    (i : Fin (n+2)) (hi : (0 : Fin (n+2)) < i)
    (x : Fin (n+1) → ℝ) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1) :
    cubeDeletedCoefficient (modelNativeFormExtension s.cubeDomain (n+1) (s.cubeForm α)) i
      (i.insertNth 1 x) = 0 := by
  have hy : i.insertNth (α := fun _ => ℝ) 1 x ∈ s.cubeDomain := by
    apply s.unitCube_mem_cubeDomain
    intro j
    by_cases hj : j = i
    · subst j
      simp
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      simpa only [Fin.insertNth_apply_succAbove] using hx k
  let y : s.cubeDomain := ⟨i.insertNth 1 x,hy⟩
  unfold cubeDeletedCoefficient
  rw [show modelNativeFormExtension s.cubeDomain (n+1) (s.cubeForm α) (i.insertNth 1 x) =
      s.cubeForm α y from modelNativeFormExtension_apply _ _ _ y]
  apply s.cubeForm_higherUpper_zero α y i hi
  change i.insertNth (α := fun _ => ℝ) 1 x i = 1
  exact Fin.insertNth_apply_same (α := fun _ => ℝ) i 1 x

end CodexAIGC.MixedHodge.SmoothSingular
