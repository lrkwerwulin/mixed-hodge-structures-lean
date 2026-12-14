import CodexAIGCKahlerExteriorEuler
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Data.Prod.Lex

/-! Actual pointwise Kähler operators of a paired real frame. The complex
structure rotates each pair, and the Kähler form is the true exterior sum.
The metric is constructed from the frame, rather than supplied as an
adjointness or sl2 hypothesis. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open ExteriorCreationContraction ExteriorFrameMetric
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
abbrev pairedFrameIndexLinearOrder (n : ℕ) : LinearOrder (Fin n × Fin 2) :=
  LinearOrder.lift' (toLex : (Fin n × Fin 2) ≃ Lex (Fin n × Fin 2)) toLex.injective
attribute [local instance] pairedFrameIndexLinearOrder

abbrev PairedFrame (n : ℕ) (M : Type*) [AddCommGroup M] [Module ℝ M] :=
  Module.Basis (Fin n × Fin 2) ℝ M

def frameComplexStructure (b : PairedFrame n M) : Module.End ℝ M :=
  b.constr ℝ (fun i => if i.2 = 0 then b (i.1, 1) else -b (i.1, 0))

@[simp] theorem frameComplexStructure_zero (b : PairedFrame n M) (a : Fin n) :
    frameComplexStructure b (b (a, 0)) = b (a, 1) := by
  rw [frameComplexStructure, Module.Basis.constr_basis]
  simp

@[simp] theorem frameComplexStructure_one (b : PairedFrame n M) (a : Fin n) :
    frameComplexStructure b (b (a, 1)) = -b (a, 0) := by
  rw [frameComplexStructure, Module.Basis.constr_basis]
  simp

theorem frameComplexStructure_squared (b : PairedFrame n M) :
    frameComplexStructure b * frameComplexStructure b = -1 := by
  apply b.ext
  rintro ⟨a, i⟩
  fin_cases i <;> simp [Module.End.mul_apply]

theorem frameComplexStructure_metric (b : PairedFrame n M) (x y : M) :
    basisMetric b (frameComplexStructure b x) (frameComplexStructure b y) =
      basisMetric b x y := by
  have h : ((basisMetric b).comp (frameComplexStructure b)).compl₂
      (frameComplexStructure b) = basisMetric b := by
    apply basisMetric_unique
    rintro ⟨a, i⟩ ⟨c, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.comp_apply, LinearMap.compl₂_apply, map_neg, basisMetric_basis]
  exact congrArg (fun g : M →ₗ[ℝ] M →ₗ[ℝ] ℝ => g x y) h

def frameKahlerForm (b : PairedFrame n M) : ExteriorAlgebra ℝ M :=
  ∑ a : Fin n, ExteriorAlgebra.ι ℝ (b (a, 0)) * ExteriorAlgebra.ι ℝ (b (a, 1))

theorem frameKahlerForm_degree_two (b : PairedFrame n M) :
    frameKahlerForm b ∈ ExteriorAlgebra.exteriorPower ℝ 2 M := by
  change frameKahlerForm b ∈ (LinearMap.range (ExteriorAlgebra.ι ℝ)) ^ 2
  rw [pow_two]
  apply Submodule.sum_mem
  intro a _
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

def frameLefschetzRaising (b : PairedFrame n M) : Module.End ℝ (ExteriorAlgebra ℝ M) :=
  ∑ a : Fin n, pairRaising b (a, 0) (a, 1)

def frameLefschetzLowering (b : PairedFrame n M) : Module.End ℝ (ExteriorAlgebra ℝ M) :=
  ∑ a : Fin n, pairLowering b (a, 0) (a, 1)

def frameDegreeCartan (b : PairedFrame n M) : Module.End ℝ (ExteriorAlgebra ℝ M) :=
  ∑ a : Fin n, pairCartan b (a, 0) (a, 1)

theorem frameDegreeCartan_eq_euler (b : PairedFrame n M) :
    frameDegreeCartan b = frameEuler b - (n : ℝ) • 1 := by
  simp only [frameDegreeCartan, pairCartan, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    frameEuler, Fintype.sum_prod_type, Fin.sum_univ_two, Nat.cast_smul_eq_nsmul]

theorem frameDegreeCartan_degree (b : PairedFrame n M) (k : ℕ) (x : ⋀[ℝ]^k M) :
    frameDegreeCartan b (x : ExteriorAlgebra ℝ M) =
      ((k : ℝ) - n) • (x : ExteriorAlgebra ℝ M) := by
  rw [frameDegreeCartan_eq_euler]
  change frameEuler b (x : ExteriorAlgebra ℝ M) - (n : ℝ) • (x : ExteriorAlgebra ℝ M) = _
  rw [frameEuler_degree b k x, sub_smul]
  simp only [Nat.cast_smul_eq_nsmul]

theorem frameLefschetzRaising_wedge (b : PairedFrame n M) (x : ExteriorAlgebra ℝ M) :
    frameLefschetzRaising b x = frameKahlerForm b * x := by
  simp only [frameLefschetzRaising, frameKahlerForm, LinearMap.sum_apply,
    Finset.sum_mul, pairRaising, frameCreation, Module.End.mul_apply,
    creation_apply, mul_assoc]

theorem frame_pairCartan_bracket (b : PairedFrame n M) (a : Fin n) :
    pairRaising b (a, 0) (a, 1) * pairLowering b (a, 0) (a, 1) -
      pairLowering b (a, 0) (a, 1) * pairRaising b (a, 0) (a, 1) =
        pairCartan b (a, 0) (a, 1) := by
  apply frame_pair_commutator
  intro h
  have := congrArg Prod.snd h
  norm_num at this

section OrthonormalFrame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [AddCommGroup M] [Module ℝ M] in
theorem frameComplexStructure_inner (b : OrthonormalBasis (Fin n × Fin 2) ℝ E) (x y : E) :
    inner ℝ (frameComplexStructure b.toBasis x) (frameComplexStructure b.toBasis y) =
      inner ℝ x y := by
  rw [← basisMetric_orthonormal b, ← basisMetric_orthonormal b]
  exact frameComplexStructure_metric b.toBasis x y
end OrthonormalFrame

end CodexAIGC.MixedHodge.KahlerCovectorOperators