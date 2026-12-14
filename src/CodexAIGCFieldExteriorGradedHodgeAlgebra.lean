import CodexAIGCFieldQuotientHodgeProducts
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-! Actual exterior-algebra laws and its Hodge-compatible unit and multiplication. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
variable {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

namespace FieldExteriorPower

/-- The universal alternating product equals multiplication in the actual exterior algebra. -/
theorem multiplication_eq_graded (n m : ℕ) :
    multiplication (K := K) (V := V) n m =
      fieldGradedAlgebraMultiplication (K := K) (fun j => ⋀[K]^j V) n m := by
  have h : (multiplication (K := K) (V := V) n m).comp (TensorProduct.map (mk n) (mk m)) =
      (fieldGradedAlgebraMultiplication (K := K) (fun j => ⋀[K]^j V) n m).comp
        (TensorProduct.map (mk n) (mk m)) := by
    apply TensorProduct.ext
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    apply Subtype.ext
    change (multiplication n m ((mk n (PiTensorProduct.tprod K x)) ⊗ₜ[K]
      mk m (PiTensorProduct.tprod K y)) : ExteriorAlgebra K V) =
      (mk n (PiTensorProduct.tprod K x) : ExteriorAlgebra K V) *
        (mk m (PiTensorProduct.tprod K y) : ExteriorAlgebra K V)
    rw [mk_tprod,mk_tprod,multiplication_ιMulti, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe,exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_mul_ιMulti]
  apply TensorProduct.ext'
  intro x y
  obtain ⟨a,rfl⟩ := mk_surjective (K := K) n x
  obtain ⟨b,rfl⟩ := mk_surjective (K := K) m y
  exact LinearMap.congr_fun h (a ⊗ₜ[K] b)

theorem mk_zero_one :
    mk (K := K) (V := V) 0 (GradedMonoid.GOne.one (A := fun j => TensorPower K j V)) =
      GradedMonoid.GOne.one (A := fun j => ⋀[K]^j V) := by
  apply Subtype.ext
  change (mk 0 (PiTensorProduct.tprod K (Fin.elim0 : Fin 0 → V)) : ExteriorAlgebra K V) = 1
  rw [mk_tprod, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply]

theorem unit_projection :
    fieldGradedAlgebraUnit (K := K) (fun j => ⋀[K]^j V) =
      (mk 0).comp (TensorPower.algebraMap₀ (R := K) (M := V)).toLinearMap := by
  apply LinearMap.ext
  intro r
  change r • GradedMonoid.GOne.one (A := fun j => ⋀[K]^j V) = mk 0 (TensorPower.algebraMap₀ r)
  rw [TensorPower.algebraMap₀_eq_smul_one, map_smul, mk_zero_one]

end FieldExteriorPower

variable [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] [FiniteDimensional K V] {k : ℤ}
namespace FieldPureHodgeStructure

/-- The actual zero-degree exterior unit has Hodge type (0,0). -/
def exteriorPowerUnit (H : FieldPureHodgeStructure K V k) :
    FieldPureHodgeMorphism (scalarUnit (K := K)) ((H.exteriorPower 0).reweight (by simp)) where
  linear := fieldGradedAlgebraUnit (K := K) (fun j => ⋀[K]^j V)
  preserves := by
    intro p
    rw [reweight_hodge_step, FieldExteriorPower.unit_projection,
      LinearMap.baseChange_comp, Submodule.map_comp, exteriorPower_hodge_step]
    exact Submodule.map_mono (by
      simpa only [tensorPowerUnit, reweight_hodge_step] using H.tensorPowerUnit.preserves p)

/-- The genuine exterior algebra with all inherited algebra laws and derived Hodge compatibility. -/
def exteriorAlgebra (H : FieldPureHodgeStructure K V k) :
    FieldGradedPureHodgeAlgebra K (fun j => ⋀[K]^j V) k where
  hodge := H.exteriorPower
  multiplicative := by
    intro n m p
    rw [← FieldExteriorPower.multiplication_eq_graded]
    simpa only [exteriorPowerMultiplication, reweight_hodge_step] using
      (H.exteriorPowerMultiplication n m).preserves p
  unital := by
    intro p
    simpa only [exteriorPowerUnit, reweight_hodge_step] using H.exteriorPowerUnit.preserves p

end FieldPureHodgeStructure
end CodexAIGC.MixedHodge
