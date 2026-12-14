import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Algebraic representations of a split torus use its actual group-algebra
Hopf algebra and a genuine coassociative counital coaction. No character
decomposition is a field of the representation. The complex Deligne torus
is the specialization to the lattice Z x Z over C. -/
noncomputable section
open scoped TensorProduct
universe u v w
namespace CodexAIGC.MixedHodge.SplitTorus
variable (K : Type u) [Field K] (I : Type v) [AddCommGroup I]

abbrev CoordinateAlgebra := AddMonoidAlgebra K I

def character (i : I) : CoordinateAlgebra K I := Finsupp.single i 1

@[simp] theorem character_zero : character K I 0 = 1 := rfl

@[simp] theorem character_mul (i j : I) :
    character K I i * character K I j = character K I (i+j) := by
  simp [character, AddMonoidAlgebra.single_mul_single]

omit [AddCommGroup I] in
@[simp] theorem character_counit (i : I) :
    Coalgebra.counit (R := K) (character K I i) = 1 := by
  simp [character, AddMonoidAlgebra.counit_single]

omit [AddCommGroup I] in
@[simp] theorem character_comul (i : I) :
    Coalgebra.comul (R := K) (character K I i) =
      character K I i ⊗ₜ[K] character K I i := by
  simp [character, AddMonoidAlgebra.comul_single]

@[simp] theorem character_antipode (i : I) :
    HopfAlgebra.antipode K (character K I i) = character K I (-i) := by
  simp [character, AddMonoidAlgebra.antipode_single]

variable (V : Type w) [AddCommGroup V] [Module K V]

structure Comodule where
  coaction : V →ₗ[K] CoordinateAlgebra K I ⊗[K] V
  coassoc : (TensorProduct.assoc K (CoordinateAlgebra K I) (CoordinateAlgebra K I) V).toLinearMap.comp
      (((Coalgebra.comul (R := K) (A := CoordinateAlgebra K I)).rTensor V).comp coaction) =
    (coaction.lTensor (CoordinateAlgebra K I)).comp coaction
  counit : (TensorProduct.lid K V).toLinearMap.comp
      (((Coalgebra.counit (R := K) (A := CoordinateAlgebra K I)).rTensor V).comp coaction) =
    LinearMap.id

namespace Comodule
variable {K I V}

omit [AddCommGroup I] in
theorem coassoc_apply (D : Comodule K I V) (x : V) :
    TensorProduct.assoc K (CoordinateAlgebra K I) (CoordinateAlgebra K I) V
      ((Coalgebra.comul (R := K)).rTensor V (D.coaction x)) =
      D.coaction.lTensor (CoordinateAlgebra K I) (D.coaction x) :=
  LinearMap.congr_fun D.coassoc x

omit [AddCommGroup I] in
theorem counit_apply (D : Comodule K I V) (x : V) :
    TensorProduct.lid K V
      ((Coalgebra.counit (R := K)).rTensor V (D.coaction x)) = x :=
  LinearMap.congr_fun D.counit x

def weightSpace (D : Comodule K I V) (i : I) : Submodule K V :=
  LinearMap.ker (D.coaction - TensorProduct.mk K (CoordinateAlgebra K I) V (character K I i))

omit [AddCommGroup I] in
@[simp] theorem mem_weightSpace (D : Comodule K I V) (i : I) (x : V) :
    x ∈ D.weightSpace i ↔ D.coaction x = character K I i ⊗ₜ[K] x := by
  change D.coaction x - character K I i ⊗ₜ[K] x = 0 ↔ _
  exact sub_eq_zero

end Comodule
end CodexAIGC.MixedHodge.SplitTorus
