import CodexAIGCKahlerPairedFrame
import CodexAIGCRealComplexification
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Module

/-! The holomorphic/antiholomorphic block basis is a genuine basis of
C tensor_R M, obtained by an explicitly invertible complex change of
coordinates. Its two halves are actually interchanged by conjugation. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

def complexFrameBasis (b : PairedFrame n M) : Module.Basis (Fin n × Fin 2) ℂ (Carrier M) :=
  b.baseChange ℂ

def holomorphicFrame (b : PairedFrame n M) (a : Fin n) : Carrier M :=
  complexFrameBasis b (a, 0) - Complex.I • complexFrameBasis b (a, 1)

def antiholomorphicFrame (b : PairedFrame n M) (a : Fin n) : Carrier M :=
  complexFrameBasis b (a, 0) + Complex.I • complexFrameBasis b (a, 1)

def framePolarizationMap (b : PairedFrame n M) : Module.End ℂ (Carrier M) :=
  (complexFrameBasis b).constr ℂ (fun i =>
    if i.2 = 0 then holomorphicFrame b i.1 else antiholomorphicFrame b i.1)

def framePolarizationInverse (b : PairedFrame n M) : Module.End ℂ (Carrier M) :=
  (complexFrameBasis b).constr ℂ (fun i => if i.2 = 0 then
    (1/2 : ℂ) • (complexFrameBasis b (i.1,0) + complexFrameBasis b (i.1,1)) else
    (Complex.I/2) • (complexFrameBasis b (i.1,0) - complexFrameBasis b (i.1,1)))

@[simp] theorem framePolarizationMap_zero (b : PairedFrame n M) (a : Fin n) :
    framePolarizationMap b (complexFrameBasis b (a,0)) = holomorphicFrame b a := by
  rw [framePolarizationMap, Module.Basis.constr_basis]
  simp
@[simp] theorem framePolarizationMap_one (b : PairedFrame n M) (a : Fin n) :
    framePolarizationMap b (complexFrameBasis b (a,1)) = antiholomorphicFrame b a := by
  rw [framePolarizationMap, Module.Basis.constr_basis]
  simp
@[simp] theorem framePolarizationInverse_zero (b : PairedFrame n M) (a : Fin n) :
    framePolarizationInverse b (complexFrameBasis b (a,0)) =
      (1/2 : ℂ) • (complexFrameBasis b (a,0) + complexFrameBasis b (a,1)) := by
  rw [framePolarizationInverse, Module.Basis.constr_basis]
  simp
@[simp] theorem framePolarizationInverse_one (b : PairedFrame n M) (a : Fin n) :
    framePolarizationInverse b (complexFrameBasis b (a,1)) =
      (Complex.I/2) • (complexFrameBasis b (a,0) - complexFrameBasis b (a,1)) := by
  rw [framePolarizationInverse, Module.Basis.constr_basis]
  simp

private theorem I_mul_half_I : Complex.I * (Complex.I / 2) = (-1 / 2 : ℂ) := by
  rw [← mul_div_assoc, Complex.I_mul_I]

private theorem half_I_mul_I : (Complex.I / 2) * Complex.I = (-1 / 2 : ℂ) := by
  rw [mul_comm, I_mul_half_I]

theorem framePolarization_leftInverse (b : PairedFrame n M) :
    (framePolarizationInverse b).comp (framePolarizationMap b) = LinearMap.id := by
  apply (complexFrameBasis b).ext
  rintro ⟨a,j⟩
  fin_cases j
  · change framePolarizationInverse b (framePolarizationMap b (complexFrameBasis b (a,0))) = complexFrameBasis b (a,0)
    rw [framePolarizationMap_zero, holomorphicFrame, map_sub, map_smul,
      framePolarizationInverse_zero, framePolarizationInverse_one]
    simp only [smul_smul, I_mul_half_I]
    module
  · change framePolarizationInverse b (framePolarizationMap b (complexFrameBasis b (a,1))) = complexFrameBasis b (a,1)
    rw [framePolarizationMap_one, antiholomorphicFrame, map_add, map_smul,
      framePolarizationInverse_zero, framePolarizationInverse_one]
    simp only [smul_smul, I_mul_half_I]
    module

theorem framePolarization_rightInverse (b : PairedFrame n M) :
    (framePolarizationMap b).comp (framePolarizationInverse b) = LinearMap.id := by
  apply (complexFrameBasis b).ext
  rintro ⟨a,j⟩
  fin_cases j
  · change framePolarizationMap b (framePolarizationInverse b (complexFrameBasis b (a,0))) = complexFrameBasis b (a,0)
    rw [framePolarizationInverse_zero, map_smul, map_add,
      framePolarizationMap_zero, framePolarizationMap_one]
    unfold holomorphicFrame antiholomorphicFrame
    module
  · change framePolarizationMap b (framePolarizationInverse b (complexFrameBasis b (a,1))) = complexFrameBasis b (a,1)
    rw [framePolarizationInverse_one, map_smul, map_sub,
      framePolarizationMap_zero, framePolarizationMap_one]
    unfold holomorphicFrame antiholomorphicFrame
    simp only [smul_sub, smul_add, smul_smul, half_I_mul_I]
    module

def framePolarizationEquiv (b : PairedFrame n M) : Carrier M ≃ₗ[ℂ] Carrier M :=
  LinearEquiv.ofLinear (framePolarizationMap b) (framePolarizationInverse b)
    (framePolarization_rightInverse b) (framePolarization_leftInverse b)

def polarizedFrameBasis (b : PairedFrame n M) : Module.Basis (Fin n × Fin 2) ℂ (Carrier M) :=
  (complexFrameBasis b).map (framePolarizationEquiv b)

@[simp] theorem polarizedFrameBasis_zero (b : PairedFrame n M) (a : Fin n) :
    polarizedFrameBasis b (a,0) = holomorphicFrame b a := by
  rw [polarizedFrameBasis, Module.Basis.map_apply]
  change framePolarizationMap b (complexFrameBasis b (a,0)) = _
  exact framePolarizationMap_zero b a

@[simp] theorem polarizedFrameBasis_one (b : PairedFrame n M) (a : Fin n) :
    polarizedFrameBasis b (a,1) = antiholomorphicFrame b a := by
  rw [polarizedFrameBasis, Module.Basis.map_apply]
  change framePolarizationMap b (complexFrameBasis b (a,1)) = _
  exact framePolarizationMap_one b a
@[simp] theorem conj_complexFrameBasis (b : PairedFrame n M) (i : Fin n × Fin 2) :
    conj (complexFrameBasis b i) = complexFrameBasis b i := by
  simp [complexFrameBasis, Module.Basis.baseChange_apply, conj_tmul]

@[simp] theorem conj_holomorphicFrame (b : PairedFrame n M) (a : Fin n) :
    conj (holomorphicFrame b a) = antiholomorphicFrame b a := by
  simp [holomorphicFrame, antiholomorphicFrame, map_sub, map_smulₛₗ]

@[simp] theorem conj_antiholomorphicFrame (b : PairedFrame n M) (a : Fin n) :
    conj (antiholomorphicFrame b a) = holomorphicFrame b a := by
  simp only [holomorphicFrame, antiholomorphicFrame, map_add, map_smulₛₗ,
    conj_complexFrameBasis, Complex.conj_I, neg_smul]
  module

end CodexAIGC.MixedHodge.KahlerCovectorOperators