import CodexAIGCExteriorCreationContraction

/-! Naturality of the actual Clifford contraction under an actual exterior
algebra map. The covector is pulled back along the given linear map. -/
noncomputable section
namespace CodexAIGC.MixedHodge.ExteriorCreationContraction
variable {M N : Type*} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N]

theorem contraction_naturality (f : M →ₗ[ℝ] N) (d : Module.Dual ℝ N)
    (x : ExteriorAlgebra ℝ M) :
    contraction d (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map f (contraction (d.comp f) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [AlgHom.commutes, contraction, CliffordAlgebra.contractLeft_algebraMap,
      map_zero]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    simp only [map_mul, ExteriorAlgebra.map_apply_ι]
    change CliffordAlgebra.contractLeft d
      (ExteriorAlgebra.ι ℝ (f v) * ExteriorAlgebra.map f x) = _
    rw [CliffordAlgebra.contractLeft_ι_mul]
    change d (f v) • ExteriorAlgebra.map f x -
      ExteriorAlgebra.ι ℝ (f v) * contraction d (ExteriorAlgebra.map f x) = _
    rw [hx]
    simp only [contraction, CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul,
      map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.comp_apply]

end CodexAIGC.MixedHodge.ExteriorCreationContraction