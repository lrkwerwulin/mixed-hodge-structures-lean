import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-! Actual wedge multiplication and interior contraction on the exterior
algebra, with their canonical anticommutation relations. These are local
covector operators, not assumed Kähler identities on a manifold. -/
noncomputable section
namespace CodexAIGC.MixedHodge.ExteriorCreationContraction
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

def creation (v : M) : Module.End ℝ (ExteriorAlgebra ℝ M) :=
  (Algebra.lmul ℝ (ExteriorAlgebra ℝ M)).toLinearMap (ExteriorAlgebra.ι ℝ v)

def contraction (f : Module.Dual ℝ M) : Module.End ℝ (ExteriorAlgebra ℝ M) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ M)) f

@[simp] theorem creation_apply (v : M) (x : ExteriorAlgebra ℝ M) :
    creation v x = ExteriorAlgebra.ι ℝ v * x := rfl

theorem creation_squared (v : M) : (creation v).comp (creation v) = 0 := by
  apply LinearMap.ext
  intro x
  change ExteriorAlgebra.ι ℝ v * (ExteriorAlgebra.ι ℝ v * x) = 0
  rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

theorem contraction_squared (f : Module.Dual ℝ M) :
    (contraction f).comp (contraction f) = 0 := by
  apply LinearMap.ext
  intro x
  exact CliffordAlgebra.contractLeft_contractLeft (Q := (0 : QuadraticForm ℝ M)) f x

theorem creation_anticommutation (v w : M) :
    (creation v).comp (creation w) + (creation w).comp (creation v) = 0 := by
  apply LinearMap.ext
  intro x
  change ExteriorAlgebra.ι ℝ v * (ExteriorAlgebra.ι ℝ w * x) +
    ExteriorAlgebra.ι ℝ w * (ExteriorAlgebra.ι ℝ v * x) = 0
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]

theorem contraction_anticommutation (f g : Module.Dual ℝ M) :
    (contraction f).comp (contraction g) + (contraction g).comp (contraction f) = 0 := by
  apply LinearMap.ext
  intro x
  change CliffordAlgebra.contractLeft f (CliffordAlgebra.contractLeft g x) +
    CliffordAlgebra.contractLeft g (CliffordAlgebra.contractLeft f x) = 0
  rw [CliffordAlgebra.contractLeft_comm, neg_add_cancel]

theorem contraction_creation (f : Module.Dual ℝ M) (v : M) :
    (contraction f).comp (creation v) + (creation v).comp (contraction f) =
      (f v) • LinearMap.id := by
  apply LinearMap.ext
  intro x
  change CliffordAlgebra.contractLeft f (ExteriorAlgebra.ι ℝ v * x) +
    ExteriorAlgebra.ι ℝ v * CliffordAlgebra.contractLeft f x = (f v) • x
  rw [CliffordAlgebra.contractLeft_ι_mul, sub_add_cancel]

end CodexAIGC.MixedHodge.ExteriorCreationContraction
