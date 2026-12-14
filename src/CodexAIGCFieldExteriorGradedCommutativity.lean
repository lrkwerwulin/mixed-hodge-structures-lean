import CodexAIGCFieldExteriorGradedHodgeAlgebra

/-! The signed commutativity law for the actual exterior-algebra product.
Prepared source; compilation is required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.FieldExteriorPower
variable {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

private theorem generator_swap (x y : V) :
    ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y =
      -(ExteriorAlgebra.ι K y * ExteriorAlgebra.ι K x) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)

theorem multi_mul_generator (n : ℕ) (f : Fin n → V) (v : V) :
    ExteriorAlgebra.ιMulti K n f * ExteriorAlgebra.ι K v =
      ((-1 : K)^n) • (ExteriorAlgebra.ι K v * ExteriorAlgebra.ιMulti K n f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    calc
      (ExteriorAlgebra.ι K (f 0) * ExteriorAlgebra.ιMulti K n (Matrix.vecTail f)) *
          ExteriorAlgebra.ι K v =
        ExteriorAlgebra.ι K (f 0) *
          (ExteriorAlgebra.ιMulti K n (Matrix.vecTail f) * ExteriorAlgebra.ι K v) :=
        mul_assoc _ _ _
      _ = ExteriorAlgebra.ι K (f 0) *
          (((-1 : K)^n) •
            (ExteriorAlgebra.ι K v * ExteriorAlgebra.ιMulti K n (Matrix.vecTail f))) :=
        by rw [ih]
      _ = ((-1 : K)^n) •
          ((ExteriorAlgebra.ι K (f 0) * ExteriorAlgebra.ι K v) *
            ExteriorAlgebra.ιMulti K n (Matrix.vecTail f)) :=
        by rw [mul_smul_comm, ← mul_assoc]
      _ = ((-1 : K)^(n+1)) •
          (ExteriorAlgebra.ι K v *
            (ExteriorAlgebra.ι K (f 0) * ExteriorAlgebra.ιMulti K n (Matrix.vecTail f))) := by
        rw [generator_swap]
        simp [pow_succ, mul_assoc]

theorem multi_mul_signed (n m : ℕ) (f : Fin n → V) (g : Fin m → V) :
    ExteriorAlgebra.ιMulti K n f * ExteriorAlgebra.ιMulti K m g =
      ((-1 : K)^(n*m)) •
        (ExteriorAlgebra.ιMulti K m g * ExteriorAlgebra.ιMulti K n f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    calc
      ExteriorAlgebra.ιMulti K n f *
          (ExteriorAlgebra.ι K (g 0) * ExteriorAlgebra.ιMulti K m (Matrix.vecTail g)) =
        (ExteriorAlgebra.ιMulti K n f * ExteriorAlgebra.ι K (g 0)) *
          ExteriorAlgebra.ιMulti K m (Matrix.vecTail g) := (mul_assoc _ _ _).symm
      _ = (((-1 : K)^n) •
          (ExteriorAlgebra.ι K (g 0) * ExteriorAlgebra.ιMulti K n f)) *
            ExteriorAlgebra.ιMulti K m (Matrix.vecTail g) := by rw [multi_mul_generator]
      _ = ((-1 : K)^n) •
          (ExteriorAlgebra.ι K (g 0) *
            (ExteriorAlgebra.ιMulti K n f * ExteriorAlgebra.ιMulti K m (Matrix.vecTail g))) :=
        by rw [smul_mul_assoc, mul_assoc]
      _ = ((-1 : K)^(n*(m+1))) •
          ((ExteriorAlgebra.ι K (g 0) * ExteriorAlgebra.ιMulti K m (Matrix.vecTail g)) *
            ExteriorAlgebra.ιMulti K n f) := by
        rw [ih]
        simp [Nat.mul_succ, pow_add, smul_smul, mul_assoc, mul_comm]

/-- Signed commutativity holds for all homogeneous elements, not only wedges. -/
theorem homogeneous_mul_signed (n m : ℕ) (x : ⋀[K]^n V) (y : ⋀[K]^m V) :
    (x : ExteriorAlgebra K V) * (y : ExteriorAlgebra K V) =
      ((-1 : K)^(n*m)) • ((y : ExteriorAlgebra K V) * (x : ExteriorAlgebra K V)) := by
  have hx : (x : ExteriorAlgebra K V) ∈
      Submodule.span K (Set.range (ExteriorAlgebra.ιMulti K n)) := by
    simpa only [ExteriorAlgebra.ιMulti_span_fixedDegree] using x.property
  have hy : (y : ExteriorAlgebra K V) ∈
      Submodule.span K (Set.range (ExteriorAlgebra.ιMulti K m)) := by
    simpa only [ExteriorAlgebra.ιMulti_span_fixedDegree] using y.property
  refine Submodule.span_induction₂
    (p := fun x y _ _ => x*y = ((-1 : K)^(n*m)) • (y*x)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact multi_mul_signed n m f g
  · intro y _
    simp
  · intro x _
    simp
  · intro x y z _ _ _ hx hy
    simp only [add_mul,mul_add,smul_add,hx,hy]
  · intro x y z _ _ _ hy hz
    simp only [add_mul,mul_add,smul_add,hy,hz]
  · intro r x y _ _ h
    simp only [smul_mul_assoc,mul_smul_comm,h,smul_smul,mul_comm r]
  · intro r x y _ _ h
    simp only [smul_mul_assoc,mul_smul_comm,h,smul_smul,mul_comm r]

theorem multiplication_coe (n m : ℕ) (x : ⋀[K]^n V) (y : ⋀[K]^m V) :
    (multiplication n m (x ⊗ₜ[K] y) : ExteriorAlgebra K V) =
      (x : ExteriorAlgebra K V) * (y : ExteriorAlgebra K V) := by
  rw [multiplication_eq_graded]
  rfl

/-- The actual universal homogeneous multiplication obeys the Koszul sign. -/
theorem multiplication_signed_comm (n m : ℕ) (x : ⋀[K]^n V) (y : ⋀[K]^m V) :
    (multiplication n m (x ⊗ₜ[K] y) : ExteriorAlgebra K V) =
      ((-1 : K)^(n*m)) •
        (multiplication m n (y ⊗ₜ[K] x) : ExteriorAlgebra K V) := by
  rw [multiplication_coe,multiplication_coe]
  exact homogeneous_mul_signed n m x y
end CodexAIGC.MixedHodge.FieldExteriorPower
