import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.Category.ModuleCat.Basic

noncomputable section
open scoped TensorProduct
open CategoryTheory
namespace CodexAIGC.ScalarTensorMap
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {M N T : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup T] [Module R T]

def map (f : M →ₗ[R] N) : S ⊗[R] M →ₗ[S] S ⊗[R] N :=
  TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) f

theorem map_id (z : S ⊗[R] M) : map (LinearMap.id : M →ₗ[R] M) z = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul r m => rfl
  | add a b ha hb => rw [map_add, ha, hb]

theorem map_comp (f : M →ₗ[R] N) (g : N →ₗ[R] T) (z : S ⊗[R] M) :
    map g (map f z) = map (g.comp f) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r m => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

theorem functor_id {I : Type*} [Category I] (P : I ⥤ ModuleCat R) (V : I)
    (z : S ⊗[R] P.obj V) : map ((P.map (𝟙 V)).hom) z = z := by
  exact (congrArg (fun u : P.obj V ⟶ P.obj V => map (S := S) u.hom z) (P.map_id V)).trans
    (map_id z)

end CodexAIGC.ScalarTensorMap
