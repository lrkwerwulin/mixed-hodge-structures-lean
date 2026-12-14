import CodexAIGCComplexification
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Definition 1.12 in its literal finite-rank range. In particular no
finite generation or torsion-free condition is imposed on the original
integer module. Its genuine complexification is retained. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
open Module
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch01

abbrev IntegerComplexification (L : Type*) [AddCommGroup L] [Module ℤ L] :=
  Complexification.Carrier (ℚ ⊗[ℤ] L)

def integerComplexificationEquiv (L : Type*) [AddCommGroup L] [Module ℤ L] :
    IntegerComplexification L ≃ₗ[ℂ] (ℂ ⊗[ℤ] L) :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ L

/-- The data in Definition 1.12. Finite rank is measured on the actual
complexification, while the original integer module, including torsion,
is part of the object. -/
structure IntegralPureHodge (L : Type*) [AddCommGroup L] [Module ℤ L] (k : ℤ) where
  finite : FiniteDimensional ℂ (IntegerComplexification L)
  component : ℤ × ℤ → Submodule ℂ (IntegerComplexification L)
  off_weight : ∀ i : ℤ × ℤ, i.1+i.2≠k → component i=⊥
  internal : DirectSum.IsInternal component
  conjugate : ∀ p q : ℤ, Complexification.conjSubmodule (component (p,q))=component (q,p)

def IntegralPureHodge.hodgeNumber {L : Type*} [AddCommGroup L] [Module ℤ L]
    {k : ℤ} (S : IntegralPureHodge L k) (p q : ℤ) : ℕ :=
  finrank ℂ (S.component (p,q))

structure IntegralPureHodgeMorphism {L K : Type*} [AddCommGroup L] [Module ℤ L]
    [AddCommGroup K] [Module ℤ K] {k : ℤ}
    (S : IntegralPureHodge L k) (T : IntegralPureHodge K k) where
  linear : L →ₗ[ℤ] K
  preserves : ∀ i : ℤ × ℤ,
    (S.component i).map ((linear.baseChange ℚ).baseChange ℂ) ≤ T.component i

/-- Source Definition 1.12, with all defining data explicit. -/
abbrev definition_1_12 := IntegralPureHodge
abbrev definition_1_12_morphism := @IntegralPureHodgeMorphism

/-- The annihilator formula used in Definition 1.17. Its specialization
to the actual homology groups is tracked separately from this dual data. -/
def dualHodgeComponent {L : Type*} [AddCommGroup L] [Module ℤ L]
    {k : ℤ} (S : IntegralPureHodge L k) (p q : ℤ) :
    Submodule ℂ (Module.Dual ℂ (IntegerComplexification L)) where
  carrier := {φ | ∀ i : ℤ × ℤ, i ≠ (-p,-q) → ∀ v : S.component i, φ v=0}
  zero_mem' := by intro i hi v; rfl
  add_mem' := by
    intro φ ψ hφ hψ i hi v
    change φ v+ψ v=0
    rw [hφ i hi v,hψ i hi v,add_zero]
  smul_mem' := by
    intro c φ hφ i hi v
    change c*(φ v)=0
    rw [hφ i hi v,mul_zero]

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch01
