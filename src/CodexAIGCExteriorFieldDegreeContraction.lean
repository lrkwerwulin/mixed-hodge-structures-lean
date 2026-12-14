import CodexAIGCExteriorFieldContractionCofactor
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! The actual Clifford interior contraction lowers the genuine exterior
power degree; no degree-preservation assumption is introduced. -/
noncomputable section
namespace CodexAIGC.MixedHodge.FieldExteriorContraction
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

theorem contraction_degree (f : Module.Dual K M) (k : ℕ)
    {x : ExteriorAlgebra K M} (hx : x ∈ (⋀[K]^(k + 1) M)) :
    contraction f x ∈ (⋀[K]^k M) := by
  have h : (⋀[K]^(k + 1) M) ≤
      (⋀[K]^k M).comap (contraction f) := by
    rw [← exteriorPower.ιMulti_span_fixedDegree K (k + 1) M]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change contraction f (ExteriorAlgebra.ιMulti K (k + 1) v) ∈ (⋀[K]^k M)
    rw [contraction_ιMulti_cofactor]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact (exteriorPower.ιMulti K k (i.removeNth v)).property
  exact h hx

def degreeContraction (f : Module.Dual K M) (k : ℕ) :
    (⋀[K]^(k + 1) M) →ₗ[K] (⋀[K]^k M) where
  toFun x := ⟨contraction f x, contraction_degree f k x.property⟩
  map_add' x y := by apply Subtype.ext; exact map_add (contraction f) (x : ExteriorAlgebra K M) (y : ExteriorAlgebra K M)
  map_smul' r x := by apply Subtype.ext; exact map_smul (contraction f) r (x : ExteriorAlgebra K M)

@[simp] theorem degreeContraction_coe (f : Module.Dual K M) (k : ℕ)
    (x : ⋀[K]^(k + 1) M) :
    (degreeContraction f k x : ExteriorAlgebra K M) = contraction f x := rfl


theorem degreeContraction_ιMulti (f : Module.Dual K M) (k : ℕ) (v : Fin (k+1) → M) :
    degreeContraction f k (exteriorPower.ιMulti K (k+1) v) =
      ∑ i : Fin (k+1), ((-1:K)^i.val * f (v i)) •
        exteriorPower.ιMulti K k (i.removeNth v) := by
  apply Subtype.ext
  simp only [degreeContraction_coe, exteriorPower.ιMulti_apply_coe, contraction_ιMulti_cofactor,
    Submodule.coe_sum, Submodule.coe_smul_of_tower]
end CodexAIGC.MixedHodge.FieldExteriorContraction