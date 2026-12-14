import CodexAIGCKahlerCovectorOperators
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! The true exterior-algebra number operator, built from creation and
coordinate contraction, acts by the actual homogeneous degree. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open ExteriorCreationContraction
variable {ι M : Type*} [Fintype ι]
  [AddCommGroup M] [Module ℝ M]

def frameEuler (b : Module.Basis ι ℝ M) : Module.End ℝ (ExteriorAlgebra ℝ M) :=
  ∑ i, frameCreation b i * frameContraction b i

theorem frameEuler_one (b : Module.Basis ι ℝ M) : frameEuler b 1 = 0 := by
  simp [frameEuler, frameCreation, frameContraction, contraction,
    Module.End.mul_apply, CliffordAlgebra.contractLeft_one]

theorem frameEuler_creation (b : Module.Basis ι ℝ M) (v : M) (x : ExteriorAlgebra ℝ M) :
    frameEuler b (ExteriorAlgebra.ι ℝ v * x) =
      ExteriorAlgebra.ι ℝ v * x + ExteriorAlgebra.ι ℝ v * frameEuler b x := by
  have hi (i : ι) :
      ExteriorAlgebra.ι ℝ (b i) * CliffordAlgebra.contractLeft (b.coord i)
          (ExteriorAlgebra.ι ℝ v * x) =
        (b.coord i v) • (ExteriorAlgebra.ι ℝ (b i) * x) +
          ExteriorAlgebra.ι ℝ v * (ExteriorAlgebra.ι ℝ (b i) *
            CliffordAlgebra.contractLeft (b.coord i) x) := by
    rw [CliffordAlgebra.contractLeft_ι_mul, mul_sub, mul_smul_comm, ← mul_assoc]
    have hswap : ExteriorAlgebra.ι ℝ (b i) * ExteriorAlgebra.ι ℝ v =
        -(ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ (b i)) :=
      eq_neg_iff_add_eq_zero.mpr (ExteriorAlgebra.ι_add_mul_swap (R := ℝ) (M := M) (b i) v)
    rw [hswap, neg_mul, sub_neg_eq_add, mul_assoc]
  calc
    frameEuler b (ExteriorAlgebra.ι ℝ v * x) =
        ∑ i, ((b.coord i v) • (ExteriorAlgebra.ι ℝ (b i) * x) +
          ExteriorAlgebra.ι ℝ v * (ExteriorAlgebra.ι ℝ (b i) *
            CliffordAlgebra.contractLeft (b.coord i) x)) := by
      simp only [frameEuler, LinearMap.sum_apply, Module.End.mul_apply,
        frameCreation, frameContraction, creation_apply, contraction]
      exact Finset.sum_congr rfl (fun i _ => hi i)
    _ = (∑ i, (b.coord i v) • ExteriorAlgebra.ι ℝ (b i)) * x +
        ExteriorAlgebra.ι ℝ v * (∑ i, ExteriorAlgebra.ι ℝ (b i) *
          CliffordAlgebra.contractLeft (b.coord i) x) := by
      simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc]
    _ = ExteriorAlgebra.ι ℝ v * x + ExteriorAlgebra.ι ℝ v * frameEuler b x := by
      simp only [Module.Basis.coord_apply, ← map_smul, ← map_sum, b.sum_repr]
      simp only [frameEuler, LinearMap.sum_apply, Module.End.mul_apply,
        frameCreation, frameContraction, creation_apply, contraction]

theorem frameEuler_ιMulti (b : Module.Basis ι ℝ M) (k : ℕ) (v : Fin k → M) :
    frameEuler b (ExteriorAlgebra.ιMulti ℝ k v) = k • ExteriorAlgebra.ιMulti ℝ k v := by
  induction k with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply, frameEuler_one]
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, frameEuler_creation, ih]
    simp only [add_nsmul, one_nsmul, mul_smul_comm, add_comm]

variable [LinearOrder ι]

theorem frameEuler_degree (b : Module.Basis ι ℝ M) (k : ℕ) (x : ⋀[ℝ]^k M) :
    frameEuler b (x : ExteriorAlgebra ℝ M) = k • (x : ExteriorAlgebra ℝ M) := by
  have h : (frameEuler b).comp (ExteriorAlgebra.exteriorPower ℝ k M).subtype =
      k • (ExteriorAlgebra.exteriorPower ℝ k M).subtype := by
    apply (b.exteriorPower k).ext
    intro s
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, Submodule.subtype_apply,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe] using
      frameEuler_ιMulti b k (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)
  exact congrArg (fun f : (⋀[ℝ]^k M) →ₗ[ℝ] ExteriorAlgebra ℝ M => f x) h

end CodexAIGC.MixedHodge.KahlerCovectorOperators