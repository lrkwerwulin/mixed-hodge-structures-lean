import CodexAIGCPureHodgeAlgebra
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! Universal homogeneous exterior products on the actual rational exterior powers.
Finite-dimensional rational pieces are used; no geometric or integral claim is made. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
open Complexification
namespace RationalExteriorPower
variable {V N : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup N] [Module ℚ N]

/-- Fix the first block of arguments of an alternating map. -/
def rightBlock {n m : ℕ} (f : V [⋀^(Fin n ⊕ Fin m)]→ₗ[ℚ] N) (u : Fin n → V) :
    V [⋀^Fin m]→ₗ[ℚ] N where
  toMultilinearMap := f.toMultilinearMap.currySum u
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    exact f.map_eq_zero_of_eq (i := Sum.inr i) (j := Sum.inr j) (Sum.elim u v) hij
      (fun h => hne (Sum.inr.inj h))

/-- Currying in two blocks retains genuine alternation in both blocks. -/
def blockCurry {n m : ℕ} (f : V [⋀^(Fin n ⊕ Fin m)]→ₗ[ℚ] N) :
    V [⋀^Fin n]→ₗ[ℚ] (V [⋀^Fin m]→ₗ[ℚ] N) where
  toFun := rightBlock f
  map_update_add' := by
    intro _ u i a b
    apply AlternatingMap.ext
    intro v
    exact congrArg (fun h => h v) (f.toMultilinearMap.currySum.map_update_add u i a b)
  map_update_smul' := by
    intro _ u i c a
    apply AlternatingMap.ext
    intro v
    exact congrArg (fun h => h v) (f.toMultilinearMap.currySum.map_update_smul u i c a)
  map_eq_zero_of_eq' := by
    intro u i j hij hne
    apply AlternatingMap.ext
    intro v
    exact f.map_eq_zero_of_eq (i := Sum.inl i) (j := Sum.inl j) (Sum.elim u v) hij
      (fun h => hne (Sum.inl.inj h))

/-- The actual homogeneous exterior product from the two alternating universal properties. -/
def multiplication (n m : ℕ) : (⋀[ℚ]^n V) ⊗[ℚ] (⋀[ℚ]^m V) →ₗ[ℚ] (⋀[ℚ]^(n+m) V) :=
  TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv
    ((exteriorPower.alternatingMapLinearEquiv (R := ℚ) (M := V) (n := m)).toLinearMap.compAlternatingMap
      (blockCurry ((exteriorPower.ιMulti ℚ (n+m)).domDomCongr finSumFinEquiv.symm))))

@[simp] theorem multiplication_ιMulti (n m : ℕ) (x : Fin n → V) (y : Fin m → V) :
    multiplication n m ((exteriorPower.ιMulti ℚ n x) ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ m y) =
      exteriorPower.ιMulti ℚ (n+m) (Fin.append x y) := by
  simp only [multiplication,TensorProduct.lift.tmul,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    LinearMap.compAlternatingMap_apply,LinearEquiv.coe_coe]
  change exteriorPower.ιMulti ℚ (n+m) ((Sum.elim x y) ∘ finSumFinEquiv.symm) = _
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- Exterior multiplication is the genuine descent of tensor concatenation. -/
theorem multiplication_projection (n m : ℕ) :
    (multiplication (V := V) n m).comp (TensorProduct.map (mk n) (mk m)) =
      (mk (n+m)).comp (TensorPower.mulEquiv (R := ℚ) (M := V) (n := n) (m := m)).toLinearMap := by
  apply TensorProduct.ext
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  change multiplication n m ((mk n (PiTensorProduct.tprod ℚ x)) ⊗ₜ[ℚ] (mk m (PiTensorProduct.tprod ℚ y))) =
    mk (n+m) (TensorPower.mulEquiv ((PiTensorProduct.tprod ℚ x) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ y))
  simp only [mk_tprod,multiplication_ιMulti,
    ← TensorPower.gMul_def,TensorPower.tprod_mul_tprod]
end RationalExteriorPower

section QuotientTensor
variable {K A B A' B' : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']

/-- The tensor subspace of two quotient images is the genuine image of the tensor subspace. -/
theorem hodgeAlgebra_tensorSubspace_map (P : Submodule K A) (Q : Submodule K B)
    (f : A →ₗ[K] A') (g : B →ₗ[K] B') :
    tensorSubspace (P.map f) (Q.map g) = (tensorSubspace P Q).map (TensorProduct.map f g) := by
  simp only [tensorSubspace,TensorProduct.range_mapIncl,Submodule.map₂_map_map,Submodule.map_map₂]
  congr 1
end QuotientTensor

section QuotientHodgeTensor
variable {A B A' B' : Type*}
  [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
  [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
  [AddCommGroup A'] [Module ℚ A'] [FiniteDimensional ℚ A']
  [AddCommGroup B'] [Module ℚ B'] [FiniteDimensional ℚ B'] {k l : ℤ}

omit [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
  [FiniteDimensional ℚ A'] [FiniteDimensional ℚ B'] in
private theorem quotientTensorComplex_naturality (f : A →ₗ[ℚ] A') (g : B →ₗ[ℚ] B') :
    ((TensorProduct.map f g).baseChange ℂ).comp
      (tensorComplexificationEquiv (V := A) (U := B)).symm.toLinearMap =
    (tensorComplexificationEquiv (V := A') (U := B')).symm.toLinearMap.comp
      (TensorProduct.map (f.baseChange ℂ) (g.baseChange ℂ)) := by
  ext v u
  simp [tensorComplexificationEquiv_symm_tmul]

/-- Quotient filtrations commute with the genuine tensor convolution. -/
theorem quotient_tensor_hodge_step (H : PureHodgeStructure A k) (G : PureHodgeStructure B l)
    (H' : PureHodgeStructure A' k) (G' : PureHodgeStructure B' l)
    (f : A →ₗ[ℚ] A') (g : B →ₗ[ℚ] B')
    (hf : ∀ p,H'.hodge.step p=(H.hodge.step p).map (f.baseChange ℂ))
    (hg : ∀ p,G'.hodge.step p=(G.hodge.step p).map (g.baseChange ℂ)) (p : ℤ) :
    (H'.tensor G').hodge.step p =
      ((H.tensor G).hodge.step p).map ((TensorProduct.map f g).baseChange ℂ) := by
  rw [H'.tensor_hodge_step,H.tensor_hodge_step,Submodule.map_iSup]
  apply iSup_congr
  intro a
  rw [hf,hg,hodgeAlgebra_tensorSubspace_map,← Submodule.map_comp,
    ← quotientTensorComplex_naturality,Submodule.map_comp]
end QuotientHodgeTensor

namespace PureHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {k : ℤ}

/-- Actual exterior-algebra multiplication is a pure Hodge morphism in every pair of degrees. -/
def exteriorPowerMultiplication (H : PureHodgeStructure V k) (n m : ℕ) :
    PureHodgeMorphism ((H.exteriorPower n).tensor (H.exteriorPower m))
      ((H.exteriorPower (n+m)).reweight (by push_cast; ring)) where
  linear := RationalExteriorPower.multiplication n m
  preserves := by
    intro p
    rw [reweight_hodge_step,quotient_tensor_hodge_step (H.tensorPower n) (H.tensorPower m)
      (H.exteriorPower n) (H.exteriorPower m) (RationalExteriorPower.mk n)
      (RationalExteriorPower.mk m) (H.exteriorPower_hodge_step n) (H.exteriorPower_hodge_step m),
      ← Submodule.map_comp,← LinearMap.baseChange_comp,
      RationalExteriorPower.multiplication_projection,LinearMap.baseChange_comp,
      Submodule.map_comp,H.exteriorPower_hodge_step]
    exact Submodule.map_mono (H.tensorPowerMul_preserves n m p)
end PureHodgeStructure
end CodexAIGC.MixedHodge