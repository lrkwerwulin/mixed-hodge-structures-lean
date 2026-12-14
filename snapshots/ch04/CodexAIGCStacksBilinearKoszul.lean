import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from AxiomMath/Stacks at c496df0d9beea9deaeabcea8492605f9a0a2313b
Source: https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/CategoryTheory/Sites/Cohomology/ChaoticSite/SymmetricPowerVanishing/HomogeneousKoszulComplex.lean
The upstream proof is reused under the user's explicit trust instruction (2026-11-17).
Only namespace/import/attribute compatibility changes are intended; Lean 4.31 checks the proof.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped TensorProduct
namespace CodexAIGC.Stacks.ChaoticSite
universe u v w
section Koszul


open scoped TensorProduct

variable {B M P Q T : Type*} [CommRing B] [AddCommGroup M] [Module B M]
  [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
  [AddCommGroup T] [Module B T]

/-- The additive group structure on the exterior power `∧^p M`. -/
local instance (p : ℕ) : AddCommGroup (⋀[B]^p M) := inferInstance

/-- For a bilinear map `a : M → P → Q`, the map sending `x : M` to the alternating map
`(v, z) ↦ (v₁ ∧ ⋯ ∧ v_p) ⊗ a x z`. -/
def koszulAlternating (a : M →ₗ[B] P →ₗ[B] Q) (p : ℕ) :
    M →ₗ[B] M [⋀^Fin p]→ₗ[B] (P →ₗ[B] (⋀[B]^p M) ⊗[B] Q) where
  toFun x := ((TensorProduct.mk B (⋀[B]^p M) Q).compl₂
    (a x)).compAlternatingMap (exteriorPower.ιMulti B p)
  map_add' x y := by
    ext v z
    simp [TensorProduct.tmul_add]
  map_smul' r x := by
    ext v z
    simp

/-- The Koszul differential `∧^{p+1} M ⊗ P → ∧^p M ⊗ Q` of a bilinear map `a : M → P → Q`,
given on generators by `koszulDifferential_tmul`. -/
def koszulDifferential (a : M →ₗ[B] P →ₗ[B] Q) (p : ℕ) :
    (⋀[B]^(p + 1) M) ⊗[B] P →ₗ[B] (⋀[B]^p M) ⊗[B] Q :=
  TensorProduct.lift ((exteriorPower.alternatingMapLinearEquiv
    (R := B) (M := M) (N := P →ₗ[B] ((⋀[B]^p M) ⊗[B] Q)))
      (AlternatingMap.alternatizeUncurryFin (R := B) (M := M)
        (N := P →ₗ[B] ((⋀[B]^p M) ⊗[B] Q)) (koszulAlternating a p)))

/-- The Koszul differential sends `(v₀ ∧ ⋯ ∧ v_p) ⊗ z` to
`∑ᵢ (-1)ⁱ (v₀ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ v_p) ⊗ a vᵢ z`. -/
lemma koszulDifferential_tmul (a : M →ₗ[B] P →ₗ[B] Q) (p : ℕ)
    (v : Fin (p + 1) → M) (z : P) :
    koszulDifferential a p (exteriorPower.ιMulti B (p + 1) v ⊗ₜ[B] z) =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        (exteriorPower.ιMulti B p (i.removeNth v) ⊗ₜ[B] a (v i) z) := by
  simp [koszulDifferential, AlternatingMap.alternatizeUncurryFin_apply,
    koszulAlternating, TensorProduct.smul_tmul']

/-- Linear maps out of `∧^n M ⊗ P` are equal if they agree on all `(v₁ ∧ ⋯ ∧ v_n) ⊗ z`. -/
private theorem exteriorPower_tensor_ext {n : ℕ} {f g : (⋀[B]^n M) ⊗[B] P →ₗ[B] Q}
    (h : ∀ (v : Fin n → M) (z : P),
      f (exteriorPower.ιMulti B n v ⊗ₜ[B] z) = g (exteriorPower.ιMulti B n v ⊗ₜ[B] z)) :
    f = g := by
  apply TensorProduct.ext
  apply exteriorPower.linearMap_ext (R := B) (M := M) (N := P →ₗ[B] Q)
  ext v z
  exact h v z

/-- For bilinear maps `a : M → P → Q` and `b : M → Q → T`, the map sending `x, y : M` to the
alternating map `(v, z) ↦ (v₁ ∧ ⋯ ∧ v_p) ⊗ b y (a x z)`. -/
def koszulBialternating (a : M →ₗ[B] P →ₗ[B] Q)
    (b : M →ₗ[B] Q →ₗ[B] T) (p : ℕ) :
    M →ₗ[B] M →ₗ[B] M [⋀^Fin p]→ₗ[B]
      (P →ₗ[B] (⋀[B]^p M) ⊗[B] T) where
  toFun x := {
    toFun y := ((TensorProduct.mk B (⋀[B]^p M) T).compl₂
      ((b y).comp (a x))).compAlternatingMap (exteriorPower.ιMulti B p)
    map_add' y z := by
      ext v t
      simp [TensorProduct.tmul_add]
    map_smul' r y := by
      ext v t
      simp }
  map_add' x y := by
    ext z v t
    simp [TensorProduct.tmul_add]
  map_smul' r x := by
    ext z v t
    simp

/-- If `b y (a x z) = b x (a y z)` for all `x y z`, then the composite of two Koszul
differentials, for `a` followed by `b`, is zero. -/
lemma koszulDifferential_comp
    (a : M →ₗ[B] P →ₗ[B] Q) (b : M →ₗ[B] Q →ₗ[B] T)
    (h : ∀ x y z, b y (a x z) = b x (a y z)) (p : ℕ) :
    (koszulDifferential b p).comp (koszulDifferential a (p + 1)) = 0 := by
  have hs : ∀ x y, koszulBialternating a b p x y =
      koszulBialternating a b p y x := by
    intro x y
    ext v z
    exact congrArg (fun t => exteriorPower.ιMulti B p v ⊗ₜ[B] t) (h x y z)
  have hz := AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric
    (R := B) (M := M) (N := P →ₗ[B] ((⋀[B]^p M) ⊗[B] T))
    (f := koszulBialternating a b p) hs
  refine exteriorPower_tensor_ext fun v z => ?_
  change koszulDifferential b p
    (koszulDifferential a (p + 1) (exteriorPower.ιMulti B (p + 2) v ⊗ₜ[B] z)) = 0
  have he := congrArg (fun f => f v z) hz
  simpa [koszulDifferential_tmul, map_sum, map_zsmul,
    AlternatingMap.alternatizeUncurryFin_apply, LinearMap.comp_apply,
    AlternatingMap.alternatizeUncurryFinLM_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.smul_sum, zero_apply,
    LinearMap.zero_apply, koszulBialternating, LinearMap.compAlternatingMap_apply,
    LinearMap.compl₂_apply, TensorProduct.mk_apply] using he

/-- The Koszul differential is natural: linear maps `f`, `g`, `h` intertwining the bilinear maps
`a` and `b` commute with the Koszul differentials of `a` and `b`. -/
lemma koszulDifferential_naturality
    {N P' Q' : Type*} [AddCommGroup N] [Module B N]
    [AddCommGroup P'] [Module B P'] [AddCommGroup Q'] [Module B Q']
    (a : M →ₗ[B] P →ₗ[B] Q) (b : N →ₗ[B] P' →ₗ[B] Q')
    (f : M →ₗ[B] N) (g : P →ₗ[B] P') (h : Q →ₗ[B] Q')
    (hab : ∀ x z, h (a x z) = b (f x) (g z)) (p : ℕ) :
    (TensorProduct.map (exteriorPower.map p f) h).comp (koszulDifferential a p) =
      (koszulDifferential b p).comp
        (TensorProduct.map (exteriorPower.map (p + 1) f) g) := by
  refine exteriorPower_tensor_ext fun v z => ?_
  change TensorProduct.map (exteriorPower.map p f) h
      (koszulDifferential a p (exteriorPower.ιMulti B (p + 1) v ⊗ₜ[B] z)) =
    koszulDifferential b p
      (TensorProduct.map (exteriorPower.map (p + 1) f) g
        (exteriorPower.ιMulti B (p + 1) v ⊗ₜ[B] z))
  simp only [koszulDifferential_tmul, map_sum, map_zsmul,
    TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hab]
  rfl

end Koszul
end CodexAIGC.Stacks.ChaoticSite
