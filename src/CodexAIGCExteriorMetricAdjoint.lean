import CodexAIGCExteriorDegreeContraction
import CodexAIGCExteriorGramCofactor
import Mathlib.LinearAlgebra.BilinearMap

/-! Creation and the actual Clifford contraction are adjoint for the
actual positive exterior metric, proved by Gram cofactors. -/
noncomputable section
namespace CodexAIGC.MixedHodge.ExteriorCreationContraction
open ExteriorFrameMetric
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem creation_degree (v : M) (k : ℕ)
    {x : ExteriorAlgebra ℝ M} (hx : x ∈ (⋀[ℝ]^k M)) :
    creation v x ∈ (⋀[ℝ]^(k + 1) M) := by
  have h : (⋀[ℝ]^k M) ≤ (⋀[ℝ]^(k + 1) M).comap (creation v) := by
    rw [← exteriorPower.ιMulti_span_fixedDegree ℝ k M]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    change ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ιMulti ℝ k w ∈ (⋀[ℝ]^(k + 1) M)
    have he : ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ιMulti ℝ k w =
        ExteriorAlgebra.ιMulti ℝ (k + 1) (Fin.cons v w) := by
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      simp [Matrix.vecTail, Function.comp_def]
    rw [he]
    exact (exteriorPower.ιMulti ℝ (k + 1) (Fin.cons v w)).property
  exact h hx

def degreeCreation (v : M) (k : ℕ) : (⋀[ℝ]^k M) →ₗ[ℝ] (⋀[ℝ]^(k + 1) M) where
  toFun x := ⟨creation v x, creation_degree v k x.property⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add (creation v) (x : ExteriorAlgebra ℝ M) (y : ExteriorAlgebra ℝ M)
  map_smul' r x := by
    apply Subtype.ext
    exact map_smul (creation v) r (x : ExteriorAlgebra ℝ M)

@[simp] theorem degreeCreation_ιMulti (v : M) (k : ℕ) (w : Fin k → M) :
    degreeCreation v k (exteriorPower.ιMulti ℝ k w) =
      exteriorPower.ιMulti ℝ (k + 1) (Fin.cons v w) := by
  apply Subtype.ext
  change ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ιMulti ℝ k w = _
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
  simp [Matrix.vecTail, Function.comp_def]

@[simp] theorem degreeContraction_ιMulti (f : Module.Dual ℝ M) (k : ℕ)
    (z : Fin (k + 1) → M) :
    degreeContraction f k (exteriorPower.ιMulti ℝ (k + 1) z) =
      ∑ i : Fin (k + 1), ((-1 : ℝ) ^ i.val * f (z i)) •
        exteriorPower.ιMulti ℝ k (i.removeNth z) := by
  apply Subtype.ext
  simpa only [degreeContraction_coe, exteriorPower.ιMulti_apply_coe,
    Submodule.coe_sum, Submodule.coe_smul] using contraction_ιMulti_cofactor f k z

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

theorem metric_creation_contraction_ιMulti (b : Module.Basis ι ℝ M)
    (v : M) (k : ℕ) (w : Fin k → M) (z : Fin (k + 1) → M) :
    exteriorMetric b (k + 1) (degreeCreation v k (exteriorPower.ιMulti ℝ k w))
        (exteriorPower.ιMulti ℝ (k + 1) z) =
      exteriorMetric b k (exteriorPower.ιMulti ℝ k w)
        (degreeContraction (basisMetric b v) k (exteriorPower.ιMulti ℝ (k + 1) z)) := by
  rw [degreeCreation_ιMulti, degreeContraction_ιMulti,
    exteriorMetric_creation_ιMulti_cofactor]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem metric_creation_contraction (b : Module.Basis ι ℝ M) (v : M) (k : ℕ)
    (x : ⋀[ℝ]^k M) (y : ⋀[ℝ]^(k + 1) M) :
    exteriorMetric b (k + 1) (degreeCreation v k x) y =
      exteriorMetric b k x (degreeContraction (basisMetric b v) k y) := by
  have h : (exteriorMetric b (k + 1)).comp (degreeCreation v k) =
      (exteriorMetric b k).compl₂ (degreeContraction (basisMetric b v) k) := by
    apply (b.exteriorPower k).ext
    intro s
    apply (b.exteriorPower (k + 1)).ext
    intro t
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family]
    exact metric_creation_contraction_ιMulti b v k _ _
  exact congrArg (fun T => T x y) h
end CodexAIGC.MixedHodge.ExteriorCreationContraction