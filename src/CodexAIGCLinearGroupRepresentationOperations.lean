import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Genuine linear group-representation operations on tensor products,
direct sums and actual linear-equivalence transports. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.LinearGroupRepresentation
open scoped TensorProduct DirectSum
variable {K : Type*} [CommRing K] {G : Type*} [Monoid G]
  {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

def tensorTrivial (ρ : G →* Module.End K A) : G →* Module.End K (A ⊗[K] B) where
  toFun g := TensorProduct.map (ρ g) LinearMap.id
  map_one' := by
    change TensorProduct.map (ρ 1) (LinearMap.id : B →ₗ[K] B) = LinearMap.id
    rw [ρ.map_one, Module.End.one_eq_id, TensorProduct.map_id]
  map_mul' g h := by
    change TensorProduct.map (ρ (g*h)) (LinearMap.id : B →ₗ[K] B) =
      TensorProduct.map (ρ g) LinearMap.id * TensorProduct.map (ρ h) LinearMap.id
    rw [ρ.map_mul]
    exact TensorProduct.map_mul (ρ g) (ρ h) LinearMap.id LinearMap.id

@[simp] theorem tensorTrivial_tmul (ρ : G →* Module.End K A)
    (g : G) (a : A) (b : B) :
    tensorTrivial (B := B) ρ g (a ⊗ₜ[K] b) = ρ g a ⊗ₜ[K] b :=
  TensorProduct.map_tmul _ _ _ _

def transport (e : A ≃ₗ[K] B) (ρ : G →* Module.End K A) : G →* Module.End K B where
  toFun g := e.toLinearMap.comp ((ρ g).comp e.symm.toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro b
    change e (ρ 1 (e.symm b)) = b
    rw [ρ.map_one]
    exact e.apply_symm_apply b
  map_mul' g h := by
    apply LinearMap.ext
    intro b
    change e (ρ (g*h) (e.symm b)) = e (ρ g (e.symm (e (ρ h (e.symm b)))))
    rw [ρ.map_mul, e.symm_apply_apply]
    rfl

@[simp] theorem transport_apply (e : A ≃ₗ[K] B) (ρ : G →* Module.End K A)
    (g : G) (b : B) : transport e ρ g b = e (ρ g (e.symm b)) := rfl

theorem transport_equivariant (e : A ≃ₗ[K] B) (ρ : G →* Module.End K A)
    (g : G) (a : A) : transport e ρ g (e a) = e (ρ g a) := by
  simp only [transport_apply, LinearEquiv.symm_apply_apply]

section DirectSum
variable {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]

def directSum (ρ : ∀ i, G →* Module.End K (M i)) : G →* Module.End K (⨁ i, M i) where
  toFun g := DirectSum.lmap (R := K) (fun i => ρ i g)
  map_one' := by
    change DirectSum.lmap (fun i => ρ i 1) = LinearMap.id
    simpa only [MonoidHom.map_one, Module.End.one_eq_id] using
      (DirectSum.lmap_id (R := K) (M := M))
  map_mul' g h := by
    change DirectSum.lmap (fun i => ρ i (g*h)) =
      (DirectSum.lmap (fun i => ρ i g)).comp (DirectSum.lmap (fun i => ρ i h))
    rw [← DirectSum.lmap_comp]
    simp only [MonoidHom.map_mul, Module.End.mul_eq_comp]

@[simp] theorem directSum_lof [DecidableEq ι] (ρ : ∀ i, G →* Module.End K (M i))
    (g : G) (i : ι) (x : M i) :
    directSum ρ g (DirectSum.lof K ι M i x) = DirectSum.lof K ι M i (ρ i g x) :=
  DirectSum.lmap_lof _ _ _

end DirectSum
end CodexAIGC.MixedHodge.LinearGroupRepresentation
