import CodexAIGCExteriorContractionCofactor
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! The actual Clifford interior contraction lowers the genuine exterior
power degree; no degree-preservation assumption is introduced. -/
noncomputable section
namespace CodexAIGC.MixedHodge.ExteriorCreationContraction
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem contraction_degree (f : Module.Dual ℝ M) (k : ℕ)
    {x : ExteriorAlgebra ℝ M} (hx : x ∈ (⋀[ℝ]^(k + 1) M)) :
    contraction f x ∈ (⋀[ℝ]^k M) := by
  have h : (⋀[ℝ]^(k + 1) M) ≤
      (⋀[ℝ]^k M).comap (contraction f) := by
    rw [← exteriorPower.ιMulti_span_fixedDegree ℝ (k + 1) M]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change contraction f (ExteriorAlgebra.ιMulti ℝ (k + 1) v) ∈ (⋀[ℝ]^k M)
    rw [contraction_ιMulti_cofactor]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact (exteriorPower.ιMulti ℝ k (i.removeNth v)).property
  exact h hx

def degreeContraction (f : Module.Dual ℝ M) (k : ℕ) :
    (⋀[ℝ]^(k + 1) M) →ₗ[ℝ] (⋀[ℝ]^k M) where
  toFun x := ⟨contraction f x, contraction_degree f k x.property⟩
  map_add' x y := by apply Subtype.ext; exact map_add (contraction f) (x : ExteriorAlgebra ℝ M) (y : ExteriorAlgebra ℝ M)
  map_smul' r x := by apply Subtype.ext; exact map_smul (contraction f) r (x : ExteriorAlgebra ℝ M)

@[simp] theorem degreeContraction_coe (f : Module.Dual ℝ M) (k : ℕ)
    (x : ⋀[ℝ]^(k + 1) M) :
    (degreeContraction f k x : ExteriorAlgebra ℝ M) = contraction f x := rfl

end CodexAIGC.MixedHodge.ExteriorCreationContraction