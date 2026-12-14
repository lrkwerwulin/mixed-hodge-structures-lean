import CodexAIGCExtendedSimplexCollapsedCubeFaces
import CodexAIGCExtendedSimplexCubeDerivativeIntegral

/-! The genuine signed cubical boundary is the native simplex boundary:
collapsed upper faces vanish and every other term is a proved face integral. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff BigOperators
open TopologicalSpace Set MeasureTheory BoxIntegral
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

omit [I.Boundaryless] in
theorem ExtendedSimplex.cubeHigherUpper_integral_zero {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (α : SmoothForm (M := M) I n)
    (i : Fin (n+1)) (hi : i ≠ 0) :
    (∫ x in (unitCubeBox n : Set (Fin n → ℝ)),
      cubeDeletedCoefficient (modelNativeFormExtension s.cubeDomain n (s.cubeForm α)) i
        (i.insertNth 1 x)) = 0 := by
  cases n with
  | zero =>
    have hz : i = 0 := by omega
    exact (hi hz).elim
  | succ n =>
    trans ∫ x in (unitCubeBox (n+1) : Set (Fin (n+1) → ℝ)), (0:ℝ)
    · apply setIntegral_congr_fun (Box.measurableSet_coe _)
      intro x hx
      apply s.cubeHigherUpper_extensionCoefficient_zero α i (Fin.pos_iff_ne_zero.mpr hi) x
      have h := (unitCubeBox (n+1)).coe_subset_Icc hx
      exact fun j => ⟨h.1 j,h.2 j⟩
    · simp

theorem ExtendedSimplex.cubicalBoundary_eq_simplexBoundary {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (α : SmoothForm (M := M) I n) :
    cubicalBoundaryBochnerIntegral (unitCubeBox (n+1))
      (modelNativeFormExtension s.cubeDomain n (s.cubeForm α)) =
      ∑ j : Fin (n+2), (-1:ℝ)^j.val * (s.face j).cubeIntegral α := by
  let upper := fun i : Fin (n+1) => ∫ x in (unitCubeBox n : Set (Fin n → ℝ)),
    cubeDeletedCoefficient (modelNativeFormExtension s.cubeDomain n (s.cubeForm α)) i
      (i.insertNth 1 x)
  let lower := fun i : Fin (n+1) => ∫ x in (unitCubeBox n : Set (Fin n → ℝ)),
    cubeDeletedCoefficient (modelNativeFormExtension s.cubeDomain n (s.cubeForm α)) i
      (i.insertNth 0 x)
  change (∑ i : Fin (n+1), (-1:ℝ)^i.val * (upper i - lower i)) = _
  have hu : (∑ i : Fin (n+1), (-1:ℝ)^i.val * upper i) = (s.face 0).cubeIntegral α := by
    rw [Finset.sum_eq_single (0 : Fin (n+1))]
    · simpa [upper] using s.cubeUpperFace_integral α
    · intro i _ hi
      rw [show upper i = 0 from s.cubeHigherUpper_integral_zero α i hi, mul_zero]
    · simp
  have hl (i : Fin (n+1)) : lower i = (s.face i.succ).cubeIntegral α :=
    s.cubeLowerFace_integral i α
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hu]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  have hs : (∑ i : Fin (n+1), (-1:ℝ)^(i.val+1) * (s.face i.succ).cubeIntegral α) =
      -(∑ i : Fin (n+1), (-1:ℝ)^i.val * lower i) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hl i, pow_succ]
    ring
  rw [hs]
  ring

theorem ExtendedSimplex.cubeIntegral_stokes {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (α : SmoothForm (M := M) I n) :
    s.cubeIntegral (exteriorDerivative I α) =
      ∑ j : Fin (n+2), (-1:ℝ)^j.val * (s.face j).cubeIntegral α :=
  (s.cubeIntegral_derivative_boundary α).trans (s.cubicalBoundary_eq_simplexBoundary α)

end CodexAIGC.MixedHodge.SmoothSingular
