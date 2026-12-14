import CodexAIGCRationalizedMixedMorphisms
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Field.IsField

/-! The actual coefficient rationalization in the standing assumptions
before Definition 3.1. Being a field is an explicit source hypothesis;
it is not asserted for every Noetherian real subring. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.CanonicalRationalization

abbrev Carrier (R : Subring ℝ) := R ⊗[ℤ] ℚ

class HasField (R : Subring ℝ) : Prop where
  isField : IsField (Carrier R)

variable (R : Subring ℝ)

def realMap : Carrier R →ₐ[R] ℝ :=
  Algebra.TensorProduct.lift (Algebra.ofId R ℝ)
    ((Algebra.ofId ℚ ℝ).restrictScalars ℤ) (fun _ _ => Commute.all _ _)

@[simp] theorem realMap_tmul (r : R) (q : ℚ) :
    realMap R (r ⊗ₜ[ℤ] q)=(r : ℝ)*(q : ℝ) := rfl

instance realAlgebra : Algebra (Carrier R) ℝ := (realMap R).toRingHom.toAlgebra

instance realTower : IsScalarTower R (Carrier R) ℝ :=
  IsScalarTower.of_algebraMap_eq (R:=R) (S:=Carrier R) (A:=ℝ)
    (fun r => ((realMap R).commutes r).symm)

instance complexAlgebra : Algebra (Carrier R) ℂ :=
  ((algebraMap ℝ ℂ).comp (realMap R).toRingHom).toAlgebra

instance complexTower : IsScalarTower (Carrier R) ℝ ℂ :=
  IsScalarTower.of_algebraMap_eq (R:=Carrier R) (S:=ℝ) (A:=ℂ) (fun _ => rfl)

instance coefficientComplexTower : IsScalarTower R (Carrier R) ℂ :=
  IsScalarTower.of_algebraMap_eq (R:=R) (S:=Carrier R) (A:=ℂ) (fun r => by
    change algebraMap R ℂ r = algebraMap ℝ ℂ (realMap R (algebraMap R (Carrier R) r))
    rw [(realMap R).commutes]
    exact IsScalarTower.algebraMap_apply R ℝ ℂ r)

variable [HasField R]

instance field : Field (Carrier R) := (HasField.isField (R:=R)).toField

theorem realMap_injective : Function.Injective (realMap R) :=
  (realMap R).toRingHom.injective

def identification : Carrier R ≃ₐ[R] R ⊗[ℤ] ℚ := AlgEquiv.refl

abbrev MixedHodgeStructure (V : Type*) [AddCommGroup V] [Module R V]
    [Module.Finite R V] :=
  RationalizedCoefficientMixedHodgeStructure R (Carrier R) (identification R) V

end CodexAIGC.MixedHodge.CanonicalRationalization
