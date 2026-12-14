import CodexAIGCKahlerCovectorBracket
import Mathlib.Tactic.Abel

/-! Both remaining actual pointwise sl2 brackets are derived from the
Euler creation rule and canonical coordinate contraction relations. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open ExteriorCreationContraction

section RingIdentity
variable {A : Type*} [Ring A]
theorem car_number_contraction (a c d : A) (hcd : c * d = -(d * c)) :
    (a * c) * d - d * (a * c) = -(d * a + a * d) * c := by
  calc
    (a * c) * d - d * (a * c) = a * (c * d) - d * a * c := by noncomm_ring
    _ = a * (-(d * c)) - d * a * c := by rw [hcd]
    _ = -(d * a + a * d) * c := by noncomm_ring
end RingIdentity

variable {ι M : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] [Module ℝ M]

theorem frameEuler_contraction_commutator (b : Module.Basis ι ℝ M) (j : ι) :
    frameEuler b * frameContraction b j - frameContraction b j * frameEuler b =
      -frameContraction b j := by
  have hi (i : ι) :
      (frameCreation b i * frameContraction b i) * frameContraction b j -
        frameContraction b j * (frameCreation b i * frameContraction b i) =
          if i = j then -frameContraction b j else 0 := by
    have hcc : frameContraction b i * frameContraction b j =
        -(frameContraction b j * frameContraction b i) := by
      apply eq_neg_iff_add_eq_zero.mpr
      exact contraction_anticommutation (b.coord i) (b.coord j)
    rw [car_number_contraction _ _ _ hcc, frame_contraction_creation b j i]
    by_cases hij : i = j
    · subst i
      simp only [ite_true]
      exact neg_one_mul (frameContraction b j)
    · simp [hij, Ne.symm hij]
  rw [frameEuler, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [hi]
  simp

theorem frameEuler_contraction (b : Module.Basis ι ℝ M) (j : ι) (x : ExteriorAlgebra ℝ M) :
    frameEuler b (frameContraction b j x) =
      frameContraction b j (frameEuler b x) - frameContraction b j x := by
  have h := congrArg (fun T : Module.End ℝ (ExteriorAlgebra ℝ M) => T x)
    (frameEuler_contraction_commutator b j)
  change frameEuler b (frameContraction b j x) - frameContraction b j (frameEuler b x) =
    -frameContraction b j x at h
  exact (sub_eq_iff_eq_add.mp h).trans (by abel)

variable {n : ℕ}

theorem frameEuler_raising (b : PairedFrame n M) (x : ExteriorAlgebra ℝ M) :
    frameEuler b (frameLefschetzRaising b x) =
      frameLefschetzRaising b (frameEuler b x) + (2 : ℝ) • frameLefschetzRaising b x := by
  have hi (a : Fin n) : frameEuler b (pairRaising b (a, 0) (a, 1) x) =
      pairRaising b (a, 0) (a, 1) (frameEuler b x) + (2 : ℝ) • pairRaising b (a, 0) (a, 1) x := by
    change frameEuler b (ExteriorAlgebra.ι ℝ (b (a, 0)) *
      (ExteriorAlgebra.ι ℝ (b (a, 1)) * x)) = _
    rw [frameEuler_creation, frameEuler_creation]
    simp only [pairRaising, frameCreation, Module.End.mul_apply, creation_apply,
      mul_add, two_smul]
    abel
  simp only [frameLefschetzRaising, LinearMap.sum_apply, map_sum]
  simp_rw [hi]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum]

theorem frameEuler_lowering (b : PairedFrame n M) (x : ExteriorAlgebra ℝ M) :
    frameEuler b (frameLefschetzLowering b x) =
      frameLefschetzLowering b (frameEuler b x) - (2 : ℝ) • frameLefschetzLowering b x := by
  have hi (a : Fin n) : frameEuler b (pairLowering b (a, 0) (a, 1) x) =
      pairLowering b (a, 0) (a, 1) (frameEuler b x) - (2 : ℝ) • pairLowering b (a, 0) (a, 1) x := by
    change frameEuler b (frameContraction b (a, 1) (frameContraction b (a, 0) x)) = _
    rw [frameEuler_contraction, frameEuler_contraction]
    simp only [pairLowering, Module.End.mul_apply, map_sub, two_smul]
    abel
  simp only [frameLefschetzLowering, LinearMap.sum_apply, map_sum]
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum]

theorem frame_raising_cartan_bracket (b : PairedFrame n M) :
    frameLefschetzRaising b * frameDegreeCartan b - frameDegreeCartan b * frameLefschetzRaising b =
      (-2 : ℝ) • frameLefschetzRaising b := by
  apply LinearMap.ext
  intro x
  rw [frameDegreeCartan_eq_euler]
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_sub, map_smul, frameEuler_raising, neg_smul, two_smul]
  abel

theorem frame_lowering_cartan_bracket (b : PairedFrame n M) :
    frameLefschetzLowering b * frameDegreeCartan b - frameDegreeCartan b * frameLefschetzLowering b =
      (2 : ℝ) • frameLefschetzLowering b := by
  apply LinearMap.ext
  intro x
  rw [frameDegreeCartan_eq_euler]
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_sub, map_smul, frameEuler_lowering, two_smul]
  simp only [LinearMap.add_apply]
  abel

end CodexAIGC.MixedHodge.KahlerCovectorOperators