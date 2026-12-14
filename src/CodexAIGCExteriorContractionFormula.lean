import CodexAIGCExteriorCreationContraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-! A concrete recursive signed-deletion formula for the true interior
contraction of an exterior product. This is the algebraic input to the
metric-adjoint proof, rather than an adjointness hypothesis. -/
noncomputable section
namespace CodexAIGC.MixedHodge.ExteriorCreationContraction
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

def signedContraction (f : Module.Dual ℝ M) : List M → ExteriorAlgebra ℝ M
  | [] => 0
  | v :: vs => f v • (vs.map (ExteriorAlgebra.ι ℝ)).prod -
      ExteriorAlgebra.ι ℝ v * signedContraction f vs

theorem signedContraction_eq (f : Module.Dual ℝ M) (vs : List M) :
    signedContraction f vs = contraction f ((vs.map (ExteriorAlgebra.ι ℝ)).prod) := by
  induction vs with
  | nil =>
    change 0 = CliffordAlgebra.contractLeft f 1
    exact (CliffordAlgebra.contractLeft_one (Q := (0 : QuadraticForm ℝ M)) f).symm
  | cons v vs ih =>
    change f v • (vs.map (ExteriorAlgebra.ι ℝ)).prod -
      ExteriorAlgebra.ι ℝ v * signedContraction f vs =
        CliffordAlgebra.contractLeft f
          (ExteriorAlgebra.ι ℝ v * (vs.map (ExteriorAlgebra.ι ℝ)).prod)
    rw [CliffordAlgebra.contractLeft_ι_mul, ih]
    rfl

theorem contraction_ιMulti_signed (f : Module.Dual ℝ M) (k : ℕ) (v : Fin k → M) :
    contraction f (ExteriorAlgebra.ιMulti ℝ k v) = signedContraction f (List.ofFn v) := by
  rw [signedContraction_eq, ExteriorAlgebra.ιMulti_apply]
  simp only [List.map_ofFn, Function.comp_def]

end CodexAIGC.MixedHodge.ExteriorCreationContraction