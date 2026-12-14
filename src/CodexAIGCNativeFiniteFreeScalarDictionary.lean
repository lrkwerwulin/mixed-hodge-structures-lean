import CodexAIGCFiniteFreeTensorSheafCondition
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Actual: the actual restricted native extension functor
has the finite-free tensor coordinates. Scalar structures are taken from
native restriction itself rather than imposed compatibility data. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeFiniteFreeCoefficients
open CategoryTheory
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

abbrev scalarModule := (ModuleCat.restrictScalars f).obj (ModuleCat.of S S)

def restrictedTensorEquiv (M : ModuleCat R) :
    (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj M) ≃ₗ[R]
      scalarModule f ⊗[R] M :=
  { toFun := fun z => z
    invFun := fun z => z
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := by
      intro r z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul s m =>
          change (r • s) ⊗ₜ[R] m = r • (s ⊗ₜ[R] m)
          exact TensorProduct.smul_tmul' r s m
      | add x y hx hy => simp [smul_add, hx, hy] }

def restrictedTensorNatIso :
    ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f ≅
      FiniteFreeTensorRepresentation.tensorFunctor (R := R) (S := scalarModule f) :=
  NatIso.ofComponents (fun M => (restrictedTensorEquiv f M).toModuleIso)
    (by
      intro M N g
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul s m => rfl
      | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy)

variable {ι : Type} [Fintype ι] (b : Module.Basis ι R (scalarModule f))

def restrictedFinitePowerNatIso :
    ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f ≅
      FiniteFreeTensorRepresentation.powerFunctor (R := R) (ι := ι) :=
  restrictedTensorNatIso f ≪≫ FiniteFreeTensorRepresentation.tensorPowerNatIso b

end CodexAIGC.MixedHodge.NativeFiniteFreeCoefficients




