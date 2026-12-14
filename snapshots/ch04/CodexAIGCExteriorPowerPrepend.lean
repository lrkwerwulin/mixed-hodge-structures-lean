import Mathlib.LinearAlgebra.ExteriorPower.Basic

noncomputable section
set_option autoImplicit false
namespace CodexAIGC.ExteriorPowerPrepend
universe u v
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

def prepend (q : ℕ) : M →ₗ[R] (⋀[R]^q M) →ₗ[R] (⋀[R]^(q+1) M) where
  toFun x :=
    { toFun := fun y => ⟨ExteriorAlgebra.ι R x * y.val, by
        change _ ∈ LinearMap.range (ExteriorAlgebra.ι R) ^ (q+1)
        rw [pow_succ']
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ x) y.property⟩
      map_add' := by
        intro y z
        apply Subtype.ext
        exact mul_add _ _ _
      map_smul' := by
        intro r y
        apply Subtype.ext
        exact mul_smul_comm _ _ _ }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change ExteriorAlgebra.ι R (x+y) * z.val = _
    rw [map_add,add_mul]
    rfl
  map_smul' r x := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change ExteriorAlgebra.ι R (r • x) * z.val = _
    rw [map_smul,smul_mul_assoc]
    rfl

theorem prepend_coe (q : ℕ) (x : M) (y : ⋀[R]^q M) :
    (prepend q x y).val = ExteriorAlgebra.ι R x * y.val := rfl

theorem prepend_ιMulti (q : ℕ) (x : M) (f : Fin q → M) :
    prepend q x (exteriorPower.ιMulti R q f) =
      exteriorPower.ιMulti R (q+1) (Fin.cons x f) := by
  apply Subtype.ext
  simp only [prepend_coe,exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply,Fin.cons_zero]
  rfl

theorem prepend_anticomm (q : ℕ) (x y : M) (z : ⋀[R]^q M) :
    prepend (q+1) x (prepend q y z) = -prepend (q+1) y (prepend q x z) := by
  apply Subtype.ext
  change ExteriorAlgebra.ι R x * (ExteriorAlgebra.ι R y * z.val) =
    -(ExteriorAlgebra.ι R y * (ExteriorAlgebra.ι R x * z.val))
  rw [← mul_assoc,← mul_assoc,← neg_mul]
  exact congrArg (fun a => a * z.val) (eq_neg_of_add_eq_zero_left
    (ExteriorAlgebra.ι_add_mul_swap x y))

end CodexAIGC.ExteriorPowerPrepend
