import CodexAIGCNativeScalarExtensionTensor
import Mathlib.LinearAlgebra.Dual.BaseChange

/-! The scalar extension map for algebraic duals, with the exact evaluation
law on the native ModuleCat adjunction units. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace CodexAIGC.NativeDualScalarExtension

open MixedHodge.NativeScalarExtension

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

abbrev extension := ModuleCat.extendScalars.{0,0,0} (algebraMap R S)
abbrev dual (V : ModuleCat R) := ModuleCat.of R (Module.Dual R V)

private def tensorComparison (V : ModuleCat R) :
    S ⊗[R] Module.Dual R V →ₗ[S] Module.Dual S (S ⊗[R] V) :=
  (TensorProduct.isBaseChange R (Module.Dual R V) S).lift
    ((TensorProduct.isBaseChange R V S).toDual)

def mate (V : ModuleCat R) :
    (extension R S).obj (dual R V) ⟶ ModuleCat.of S (Module.Dual S ((extension R S).obj V)) :=
  ModuleCat.ofHom ((Module.Dual.congr (tensorEquiv (S := S) V).symm).toLinearMap.comp
    ((tensorComparison R S V).comp (tensorEquiv (S := S) (dual R V)).toLinearMap))

theorem mate_one_tmul (V : ModuleCat R) (φ : Module.Dual R V) (x : V) :
    (mate R S V ((1 : S) ⊗ₜ[R,algebraMap R S] φ))
      ((1 : S) ⊗ₜ[R,algebraMap R S] x) = algebraMap R S (φ x) := by
  change tensorComparison R S V
      (tensorEquiv (S := S) (dual R V) ((1 : S) ⊗ₜ[R,algebraMap R S] φ))
      (tensorEquiv (S := S) V ((1 : S) ⊗ₜ[R,algebraMap R S] x)) = _
  rw [tensorEquiv_tmul, tensorEquiv_tmul]
  change (TensorProduct.isBaseChange R (Module.Dual R V) S).lift
    ((TensorProduct.isBaseChange R V S).toDual)
    (TensorProduct.mk R S (Module.Dual R V) 1 φ) (TensorProduct.mk R S V 1 x) = _
  rw [IsBaseChange.lift_eq, IsBaseChange.toDual_comp_apply]

theorem linear_ext {V : ModuleCat R} {W : Type} [AddCommGroup W] [Module S W]
    (u v : (extension R S).obj V →ₗ[S] W)
    (h : ∀ x : V, u ((1 : S) ⊗ₜ[R,algebraMap R S] x) =
      v ((1 : S) ⊗ₜ[R,algebraMap R S] x)) : u = v := by
  have e : (ModuleCat.ofHom u : (extension R S).obj V ⟶ ModuleCat.of S W) =
      ModuleCat.ofHom v := by
    apply ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).homEquiv _ _).injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact h x
  exact congrArg ModuleCat.Hom.hom e

theorem naturality {V W : ModuleCat R} (f : V ⟶ W) :
    (extension R S).map (ModuleCat.ofHom f.hom.dualMap : dual R W ⟶ dual R V) ≫ mate R S V =
    mate R S W ≫ ModuleCat.ofHom ((extension R S).map f).hom.dualMap := by
  apply ModuleCat.hom_ext
  apply linear_ext R S
  intro φ
  apply linear_ext R S
  intro x
  change (mate R S V ((extension R S).map (ModuleCat.ofHom f.hom.dualMap)
      ((1 : S) ⊗ₜ[R,algebraMap R S] φ))) ((1 : S) ⊗ₜ[R,algebraMap R S] x) =
    (mate R S W ((1 : S) ⊗ₜ[R,algebraMap R S] φ))
      ((extension R S).map f ((1 : S) ⊗ₜ[R,algebraMap R S] x))
  rw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.ExtendScalars.map_tmul,
    mate_one_tmul, mate_one_tmul]
  rfl

private theorem tensorComparison_eq_equiv (V : ModuleCat R) [Module.Free R V] [Module.Finite R V] :
    tensorComparison R S V = ((TensorProduct.isBaseChange R V S).toDualBaseChange).toLinearMap := by
  apply (TensorProduct.isBaseChange R (Module.Dual R V) S).algHom_ext
  intro φ
  change (TensorProduct.isBaseChange R (Module.Dual R V) S).lift
      ((TensorProduct.isBaseChange R V S).toDual)
      (TensorProduct.mk R S (Module.Dual R V) 1 φ) =
    (TensorProduct.isBaseChange R V S).toDualBaseChange ((1 : S) ⊗ₜ[R] φ)
  rw [IsBaseChange.lift_eq]
  apply (TensorProduct.isBaseChange R V S).algHom_ext
  intro x
  rw [IsBaseChange.toDual_comp_apply, IsBaseChange.toDualBaseChange_tmul, one_mul]

theorem mate_isIso (V : ModuleCat R) [Module.Free R V] [Module.Finite R V] :
    IsIso (mate R S V) := by
  let e := (tensorEquiv (S := S) (dual R V)).trans
    (((TensorProduct.isBaseChange R V S).toDualBaseChange).trans
      (Module.Dual.congr (tensorEquiv (S := S) V).symm))
  unfold mate
  rw [tensorComparison_eq_equiv]
  exact inferInstanceAs (IsIso e.toModuleIso.hom)

end CodexAIGC.NativeDualScalarExtension

#print axioms CodexAIGC.NativeDualScalarExtension.mate_one_tmul
#print axioms CodexAIGC.NativeDualScalarExtension.naturality
#print axioms CodexAIGC.NativeDualScalarExtension.mate_isIso
