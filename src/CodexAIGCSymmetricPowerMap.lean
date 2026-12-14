import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.LinearAlgebra.ExteriorPower.Basic

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace CodexAIGC.SymmetricPowerMap
universe u
variable {R : Type u} [CommRing R] {ι : Type u}
  {M N T : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T]

private theorem respects (f : M →ₗ[R] N) (x y : ⨂[R] (_ : ι), M)
    (h : addConGen (SymmetricPower.Rel R ι M) x y) :
    ((SymmetricPower.mk R ι N).comp (PiTensorProduct.map (fun _ : ι => f))) x =
      ((SymmetricPower.mk R ι N).comp (PiTensorProduct.map (fun _ : ι => f))) y := by
  induction h with
  | of x y h =>
    cases h with
    | perm e v =>
      simp only [LinearMap.comp_apply, PiTensorProduct.map_tprod]
      exact (SymmetricPower.tprod_equiv e (fun i => f (v i))).symm
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add _ _ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂]

def map (f : M →ₗ[R] N) : SymmetricPower R ι M →ₗ[R] SymmetricPower R ι N where
  __ := AddCon.lift _
    (((SymmetricPower.mk R ι N).comp (PiTensorProduct.map (fun _ : ι => f))).toAddMonoidHom)
    (respects f)
  map_smul' r x := by
    refine AddCon.induction_on x ?_
    intro z
    exact ((SymmetricPower.mk R ι N).comp
      (PiTensorProduct.map (fun _ : ι => f))).map_smul r z

@[simp] theorem map_tprod (f : M →ₗ[R] N) (v : ι → M) :
    map (ι := ι) f (SymmetricPower.tprod R v) =
      SymmetricPower.tprod R (fun i => f (v i)) := by
  change SymmetricPower.mk R ι N (PiTensorProduct.map (fun _ : ι => f)
    (PiTensorProduct.tprod R v)) = _
  rw [PiTensorProduct.map_tprod]
  rfl

theorem linearMap_ext {f g : SymmetricPower R ι M →ₗ[R] N}
    (h : ∀ v : ι → M, f (SymmetricPower.tprod R v) = g (SymmetricPower.tprod R v)) : f = g := by
  apply LinearMap.ext_on (SymmetricPower.span_tprod_eq_top R ι M)
  rintro _ ⟨v, rfl⟩
  exact h v

@[simp] theorem map_id : map (ι := ι) (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  apply linearMap_ext
  intro v
  simp only [map_tprod, LinearMap.id_apply]

@[simp] theorem map_comp (f : M →ₗ[R] N) (g : N →ₗ[R] T) :
    map (ι := ι) (g.comp f) = (map g).comp (map f) := by
  apply linearMap_ext
  intro v
  simp only [map_tprod, LinearMap.comp_apply]

theorem tensor_ext {V : Type*} [AddCommGroup V] [Module R V] {q : ℕ}
    {f g : SymmetricPower R ι M ⊗[R] ↥(⋀[R]^q V) →ₗ[R] T}
    (h : ∀ a : ι → M, ∀ b : Fin q → V,
      f (SymmetricPower.tprod R a ⊗ₜ[R] exteriorPower.ιMulti R q b) =
        g (SymmetricPower.tprod R a ⊗ₜ[R] exteriorPower.ιMulti R q b)) : f = g := by
  apply TensorProduct.curry_injective
  apply linearMap_ext
  intro a
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro b
  exact h a b

end CodexAIGC.SymmetricPowerMap
