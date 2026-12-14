import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! The tensor representations and pointwise fixed subgroup of §2.2.
The stabilizer uses every tensor bidegree, as required by errata item 1. -/

noncomputable section

open scoped TensorProduct

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The actual tensor space \(T^{m,n}V\). -/
abbrev MixedTensor (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (m n : ℕ) :=
  TensorPower K m V ⊗[K] TensorPower K n (Module.Dual K V)

private def tensorPowerMap (n : ℕ) (f : V →ₗ[K] V) :
    Module.End K (TensorPower K n V) :=
  PiTensorProduct.map (fun _ : Fin n => f)

private theorem tensorPowerMap_id (n : ℕ) :
    tensorPowerMap n (LinearMap.id : V →ₗ[K] V) = LinearMap.id :=
  PiTensorProduct.map_id

private theorem tensorPowerMap_comp (n : ℕ) (g f : V →ₗ[K] V) :
    tensorPowerMap n (g.comp f) = (tensorPowerMap n g).comp (tensorPowerMap n f) := by
  simp only [tensorPowerMap, PiTensorProduct.map_comp]

/-- On dual factors an invertible linear map acts by precomposition with
its inverse. Both ordinary and dual factors use the genuine tensor maps. -/
def mixedTensorAction (m n : ℕ) :
    (V ≃ₗ[K] V) →* Module.End K (MixedTensor K V m n) where
  toFun g := TensorProduct.map (tensorPowerMap m g.toLinearMap)
    (tensorPowerMap n (g.symm.toLinearMap.dualMap))
  map_one' := by
    change TensorProduct.map (tensorPowerMap m LinearMap.id)
      (tensorPowerMap n LinearMap.id) = LinearMap.id
    rw [tensorPowerMap_id, tensorPowerMap_id, TensorProduct.map_id]
  map_mul' g h := by
    have hdual : (g * h).symm.toLinearMap.dualMap =
        g.symm.toLinearMap.dualMap.comp h.symm.toLinearMap.dualMap := by
      ext φ x
      rfl
    change TensorProduct.map (tensorPowerMap m (g.toLinearMap.comp h.toLinearMap))
      (tensorPowerMap n ((g * h).symm.toLinearMap.dualMap)) =
      (TensorProduct.map (tensorPowerMap m g.toLinearMap)
        (tensorPowerMap n g.symm.toLinearMap.dualMap)).comp
      (TensorProduct.map (tensorPowerMap m h.toLinearMap)
        (tensorPowerMap n h.symm.toLinearMap.dualMap))
    simp only [hdual, tensorPowerMap_comp, TensorProduct.map_comp]

/-- The invariant vectors for \(H\), tested against every member of \(H\). -/
def IsFixedMixedTensor (H : Subgroup (V ≃ₗ[K] V)) {m n : ℕ}
    (x : MixedTensor K V m n) : Prop :=
  ∀ h ∈ H, mixedTensorAction m n h x = x

/-- The corrected \(\widetilde H\) from Lemma 2.17. Membership means
pointwise fixation of all \(H\)-fixed vectors, in every bidegree. -/
def mixedTensorFixedSubgroup (G H : Subgroup (V ≃ₗ[K] V)) :
    Subgroup (V ≃ₗ[K] V) where
  carrier := {g | g ∈ G ∧ ∀ (m n : ℕ) (x : MixedTensor K V m n),
    IsFixedMixedTensor H x → mixedTensorAction m n g x = x}
  one_mem' := ⟨G.one_mem, by
    intro m n x _
    rw [map_one]
    rfl⟩
  mul_mem' := by
    rintro a b ⟨haG, ha⟩ ⟨hbG, hb⟩
    refine ⟨G.mul_mem haG hbG, ?_⟩
    intro m n x hx
    rw [map_mul, Module.End.mul_apply, hb m n x hx, ha m n x hx]
  inv_mem' := by
    rintro a ⟨haG, ha⟩
    refine ⟨G.inv_mem haG, ?_⟩
    intro m n x hx
    have hprod : mixedTensorAction m n (a⁻¹ * a) x = x := by
      rw [inv_mul_cancel, map_one]
      rfl
    rw [map_mul, Module.End.mul_apply, ha m n x hx] at hprod
    exact hprod

theorem le_mixedTensorFixedSubgroup {G H : Subgroup (V ≃ₗ[K] V)} (hHG : H ≤ G) :
    H ≤ mixedTensorFixedSubgroup G H := by
  intro g hg
  exact ⟨hHG hg, fun _ _ _ hx => hx g hg⟩

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

