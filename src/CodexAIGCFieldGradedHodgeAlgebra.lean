import CodexAIGCFieldTensorPowerMultiplication

/-! Hodge structures on actual real-field graded algebras, including the actual
tensor algebra. Multiplication and unit compatibility are derived for it.
Prepared source; compilation is required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge

def fieldGradedAlgebraMultiplication {K : Type} [Field K] (A : ℕ → Type*)
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [DirectSum.GSemiring A] [DirectSum.GAlgebra K A] (n m : ℕ) :
    A n ⊗[K] A m →ₗ[K] A (n+m) :=
  TensorProduct.lift (DirectSum.gMulLHom K A)

def fieldGradedAlgebraUnit {K : Type} [Field K] (A : ℕ → Type*)
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [DirectSum.GSemiring A] : K →ₗ[K] A 0 :=
  (LinearMap.id : K →ₗ[K] K).smulRight (GradedMonoid.GOne.one : A 0)

/-- The algebra laws are those of the existing genuine graded algebra. -/
structure FieldGradedPureHodgeAlgebra (K : Type) [Field K] [Algebra K ℝ]
    [Algebra K ℂ] [IsScalarTower K ℝ ℂ] (A : ℕ → Type*)
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, FiniteDimensional K (A n)]
    [DirectSum.GSemiring A] [DirectSum.GAlgebra K A] (k : ℤ) where
  hodge : ∀ n, FieldPureHodgeStructure K (A n) ((n : ℤ)*k)
  multiplicative : ∀ n m p,
    (((hodge n).tensor (hodge m)).hodge.step p).map
      ((fieldGradedAlgebraMultiplication (K := K) A n m).baseChange ℂ) ≤ (hodge (n+m)).hodge.step p
  unital : ∀ p, ((FieldPureHodgeStructure.scalarUnit (K := K)).hodge.step p).map
    ((fieldGradedAlgebraUnit (K := K) A).baseChange ℂ) ≤ (hodge 0).hodge.step p

namespace FieldGradedPureHodgeAlgebra
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
  [∀ n, FiniteDimensional K (A n)]
  [DirectSum.GSemiring A] [DirectSum.GAlgebra K A] {k : ℤ}

def multiplication (D : FieldGradedPureHodgeAlgebra K A k) (n m : ℕ) :
    FieldPureHodgeMorphism ((D.hodge n).tensor (D.hodge m))
      ((D.hodge (n+m)).reweight (by push_cast; ring)) where
  linear := fieldGradedAlgebraMultiplication (K := K) A n m
  preserves := by
    intro p
    simpa only [FieldPureHodgeStructure.reweight_hodge_step] using D.multiplicative n m p

def unit (D : FieldGradedPureHodgeAlgebra K A k) :
    FieldPureHodgeMorphism (FieldPureHodgeStructure.scalarUnit (K := K))
      ((D.hodge 0).reweight (by simp)) where
  linear := fieldGradedAlgebraUnit (K := K) A
  preserves := by
    intro p
    simpa only [FieldPureHodgeStructure.reweight_hodge_step] using D.unital p
end FieldGradedPureHodgeAlgebra

namespace FieldPureHodgeStructure
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℤ}

def tensorPowerUnit (H : FieldPureHodgeStructure K V k) :
    FieldPureHodgeMorphism (scalarUnit (K := K)) ((H.tensorPower 0).reweight (by simp)) where
  linear := (TensorPower.algebraMap₀ (R := K) (M := V)).toLinearMap
  preserves := by
    intro p
    rw [reweight_hodge_step, tensorPower, reweight_hodge_step, transport_hodge_step]
    by_cases hp : p ≤ 0
    · simp only [scalarUnit, DecreasingFiltration.concentrated, hp, if_true,
        Submodule.comap_top, le_top]
    · simp only [scalarUnit, DecreasingFiltration.concentrated, hp, if_false,
        Submodule.map_bot, bot_le]

def tensorAlgebra (H : FieldPureHodgeStructure K V k) :
    FieldGradedPureHodgeAlgebra K (fun n => TensorPower K n V) k where
  hodge := H.tensorPower
  multiplicative := by
    intro n m p
    have he : fieldGradedAlgebraMultiplication (K := K) (fun n => TensorPower K n V) n m =
        (TensorPower.mulEquiv (R := K) (M := V) (n := n) (m := m)).toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      rfl
    rw [he]
    exact H.tensorPowerMul_preserves n m p
  unital := by
    intro p
    have he : fieldGradedAlgebraUnit (K := K) (fun n => TensorPower K n V) =
        (TensorPower.algebraMap₀ (R := K) (M := V)).toLinearMap := by
      apply LinearMap.ext
      intro r
      exact (TensorPower.algebraMap₀_eq_smul_one r).symm
    rw [he]
    simpa only [tensorPowerUnit, reweight_hodge_step, LinearEquiv.coe_coe]
      using H.tensorPowerUnit.preserves p

end FieldPureHodgeStructure
end CodexAIGC.MixedHodge
