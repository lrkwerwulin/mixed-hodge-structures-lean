import CodexAIGCQuotientGradedAlgebra
import CodexAIGCFieldSymmetricHodgeProducts

/-! The actual symmetric powers form a graded algebra by descent from tensor powers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
variable {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
namespace FieldSymmetricPower

def gradedQuotient : QuotientGradedAlgebra.Data K (fun n => TensorPower K n V)
    (fun n => SymmetricPower K (Fin n) V) where
  projection n := SymmetricPower.mk K (Fin n) V
  surjective n := LinearMap.range_eq_top.mp (SymmetricPower.range_mk K (Fin n) V)
  multiplication := multiplication
  projection_mul := by
    intro n m
    have h : fieldGradedAlgebraMultiplication (K := K) (fun n => TensorPower K n V) n m =
        (TensorPower.mulEquiv (R := K) (M := V) (n := n) (m := m)).toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      rfl
    rw [h]
    exact multiplication_projection n m

instance gSemiring : DirectSum.GSemiring (fun n => SymmetricPower K (Fin n) V) :=
  (gradedQuotient (K := K) (V := V)).gSemiring

instance gAlgebra : DirectSum.GAlgebra K (fun n => SymmetricPower K (Fin n) V) :=
  (gradedQuotient (K := K) (V := V)).gAlgebra

theorem multiplication_eq_graded (n m : ℕ) :
    multiplication (K := K) (V := V) n m =
      fieldGradedAlgebraMultiplication (K := K) (fun j => SymmetricPower K (Fin j) V) n m := by
  apply TensorProduct.ext'
  intro x y
  rfl

theorem unit_projection :
    fieldGradedAlgebraUnit (K := K) (fun j => SymmetricPower K (Fin j) V) =
      (SymmetricPower.mk K (Fin 0) V).comp (TensorPower.algebraMap₀ (R := K) (M := V)).toLinearMap := by
  apply LinearMap.ext
  intro r
  change r • (SymmetricPower.mk K (Fin 0) V
    (GradedMonoid.GOne.one (A := fun j => TensorPower K j V))) =
    SymmetricPower.mk K (Fin 0) V (TensorPower.algebraMap₀ r)
  rw [TensorPower.algebraMap₀_eq_smul_one,map_smul]

end FieldSymmetricPower

variable [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [FiniteDimensional K V] {k : ℤ}
namespace FieldPureHodgeStructure

def symmetricPowerUnit (H : FieldPureHodgeStructure K V k) :
    FieldPureHodgeMorphism (scalarUnit (K := K)) ((H.symmetricPower 0).reweight (by simp)) where
  linear := fieldGradedAlgebraUnit (K := K) (fun j => SymmetricPower K (Fin j) V)
  preserves := by
    intro p
    rw [reweight_hodge_step,FieldSymmetricPower.unit_projection,LinearMap.baseChange_comp,
      Submodule.map_comp,symmetricPower_hodge_step]
    exact Submodule.map_mono (by
      simpa only [tensorPowerUnit,reweight_hodge_step] using H.tensorPowerUnit.preserves p)

def symmetricAlgebra (H : FieldPureHodgeStructure K V k) :
    FieldGradedPureHodgeAlgebra K (fun j => SymmetricPower K (Fin j) V) k where
  hodge := H.symmetricPower
  multiplicative := by
    intro n m p
    rw [← FieldSymmetricPower.multiplication_eq_graded]
    simpa only [symmetricPowerMultiplication,reweight_hodge_step] using
      (H.symmetricPowerMultiplication n m).preserves p
  unital := by
    intro p
    simpa only [symmetricPowerUnit,reweight_hodge_step] using H.symmetricPowerUnit.preserves p

end FieldPureHodgeStructure
end CodexAIGC.MixedHodge
