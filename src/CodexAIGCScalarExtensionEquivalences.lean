import Mathlib.LinearAlgebra.TensorProduct.Submodule
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.Module.Equiv.Basic
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.ScalarExtensionEquivalences
variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

theorem baseChange_map (f : M →ₗ[R] N) (P : Submodule R M) :
    (P.map f).baseChange A = (P.baseChange A).map (f.baseChange A) := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span]
  apply congrArg (Submodule.span A)
  ext x
  constructor
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨1 ⊗ₜ[R] v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨f v, ⟨v, hv, rfl⟩, rfl⟩

theorem baseChange_comap (P : Submodule R N) (e : M ≃ₗ[R] N) :
    (P.comap e.toLinearMap).baseChange A =
      (P.baseChange A).comap (e.toLinearMap.baseChange A) := by
  have hp : P.comap e.toLinearMap = P.map e.symm.toLinearMap := by
    rw [Submodule.map_equiv_eq_comap_symm]
    rfl
  rw [hp, baseChange_map]
  have he : e.symm.toLinearMap.baseChange A = (e.baseChange R A M N).symm.toLinearMap := by
    rw [← LinearEquiv.baseChange_symm]
    exact (LinearEquiv.coe_baseChange R A N M e.symm).symm
  rw [he, Submodule.map_equiv_eq_comap_symm]
  simp only [LinearEquiv.symm_symm, LinearEquiv.coe_baseChange]
end CodexAIGC.MixedHodge.ScalarExtensionEquivalences