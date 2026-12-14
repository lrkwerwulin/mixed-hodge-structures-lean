import CodexAIGCFieldGradedHodgeAlgebra
import CodexAIGCFieldSymmetricExteriorPower
import CodexAIGCHodgeAlgebra

/-! Actual field quotient multiplication and its Hodge filtration.
Prepared source; compilation remains required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {K : Type} [Field K]
namespace FieldExteriorPower
variable {V N : Type*} [AddCommGroup V] [Module K V] [AddCommGroup N] [Module K N]

/-- Fix the first block of arguments of an alternating map. -/
def rightBlock {n m : ℕ} (f : V [⋀^(Fin n ⊕ Fin m)]→ₗ[K] N) (u : Fin n → V) :
    V [⋀^Fin m]→ₗ[K] N where
  toMultilinearMap := f.toMultilinearMap.currySum u
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    exact f.map_eq_zero_of_eq (i := Sum.inr i) (j := Sum.inr j) (Sum.elim u v) hij
      (fun h => hne (Sum.inr.inj h))

/-- Currying in two blocks retains genuine alternation in both blocks. -/
def blockCurry {n m : ℕ} (f : V [⋀^(Fin n ⊕ Fin m)]→ₗ[K] N) :
    V [⋀^Fin n]→ₗ[K] (V [⋀^Fin m]→ₗ[K] N) where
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
def multiplication (n m : ℕ) : (⋀[K]^n V) ⊗[K] (⋀[K]^m V) →ₗ[K] (⋀[K]^(n+m) V) :=
  TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv
    ((exteriorPower.alternatingMapLinearEquiv (R := K) (M := V) (n := m)).toLinearMap.compAlternatingMap
      (blockCurry ((exteriorPower.ιMulti K (n+m)).domDomCongr finSumFinEquiv.symm))))

@[simp] theorem multiplication_ιMulti (n m : ℕ) (x : Fin n → V) (y : Fin m → V) :
    multiplication n m ((exteriorPower.ιMulti K n x) ⊗ₜ[K] exteriorPower.ιMulti K m y) =
      exteriorPower.ιMulti K (n+m) (Fin.append x y) := by
  simp only [multiplication,TensorProduct.lift.tmul,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    LinearMap.compAlternatingMap_apply,LinearEquiv.coe_coe]
  change exteriorPower.ιMulti K (n+m) ((Sum.elim x y) ∘ finSumFinEquiv.symm) = _
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- Exterior multiplication is the genuine descent of tensor concatenation. -/
theorem multiplication_projection (n m : ℕ) :
    (multiplication (V := V) n m).comp (TensorProduct.map (mk n) (mk m)) =
      (mk (n+m)).comp (TensorPower.mulEquiv (R := K) (M := V) (n := n) (m := m)).toLinearMap := by
  apply TensorProduct.ext
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  change multiplication n m ((mk n (PiTensorProduct.tprod K x)) ⊗ₜ[K] (mk m (PiTensorProduct.tprod K y))) =
    mk (n+m) (TensorPower.mulEquiv ((PiTensorProduct.tprod K x) ⊗ₜ[K] PiTensorProduct.tprod K y))
  simp only [mk_tprod,multiplication_ιMulti,
    ← TensorPower.gMul_def,TensorPower.tprod_mul_tprod]
end FieldExteriorPower

variable [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

section QuotientHodgeTensor
variable {A B A' B' : Type*}
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup B] [Module K B] [FiniteDimensional K B]
  [AddCommGroup A'] [Module K A'] [FiniteDimensional K A']
  [AddCommGroup B'] [Module K B'] [FiniteDimensional K B'] {k l : ℤ}

omit [FiniteDimensional K A] [FiniteDimensional K B]
  [FiniteDimensional K A'] [FiniteDimensional K B']
  [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
private theorem fieldQuotientTensorComplex_naturality (f : A →ₗ[K] A') (g : B →ₗ[K] B') :
    ((TensorProduct.map f g).baseChange ℂ).comp
      (FieldTensor.tensorComplexificationEquiv (V := A) (U := B)).symm.toLinearMap =
    (FieldTensor.tensorComplexificationEquiv (V := A') (U := B')).symm.toLinearMap.comp
      (TensorProduct.map (f.baseChange ℂ) (g.baseChange ℂ)) := by
  ext v u
  simp [FieldTensor.tensorComplexificationEquiv_symm_tmul]

/-- Quotient filtrations commute with the genuine tensor convolution. -/
theorem field_quotient_tensor_hodge_step (H : FieldPureHodgeStructure K A k) (G : FieldPureHodgeStructure K B l)
    (H' : FieldPureHodgeStructure K A' k) (G' : FieldPureHodgeStructure K B' l)
    (f : A →ₗ[K] A') (g : B →ₗ[K] B')
    (hf : ∀ p,H'.hodge.step p=(H.hodge.step p).map (f.baseChange ℂ))
    (hg : ∀ p,G'.hodge.step p=(G.hodge.step p).map (g.baseChange ℂ)) (p : ℤ) :
    (H'.tensor G').hodge.step p =
      ((H.tensor G).hodge.step p).map ((TensorProduct.map f g).baseChange ℂ) := by
  rw [H'.tensor_hodge_step,H.tensor_hodge_step,Submodule.map_iSup]
  apply iSup_congr
  intro a
  rw [hf,hg,hodgeAlgebra_tensorSubspace_map,← Submodule.map_comp,
    ← fieldQuotientTensorComplex_naturality,Submodule.map_comp]
end QuotientHodgeTensor

namespace FieldPureHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℤ}

/-- Actual exterior-algebra multiplication is a pure Hodge morphism in every pair of degrees. -/
def exteriorPowerMultiplication (H : FieldPureHodgeStructure K V k) (n m : ℕ) :
    FieldPureHodgeMorphism ((H.exteriorPower n).tensor (H.exteriorPower m))
      ((H.exteriorPower (n+m)).reweight (by push_cast; ring)) where
  linear := FieldExteriorPower.multiplication n m
  preserves := by
    intro p
    rw [reweight_hodge_step,field_quotient_tensor_hodge_step (H.tensorPower n) (H.tensorPower m)
      (H.exteriorPower n) (H.exteriorPower m) (FieldExteriorPower.mk n)
      (FieldExteriorPower.mk m) (H.exteriorPower_hodge_step n) (H.exteriorPower_hodge_step m),
      ← Submodule.map_comp,← LinearMap.baseChange_comp,
      FieldExteriorPower.multiplication_projection,LinearMap.baseChange_comp,
      Submodule.map_comp,H.exteriorPower_hodge_step]
    exact Submodule.map_mono (H.tensorPowerMul_preserves n m p)
end FieldPureHodgeStructure
end CodexAIGC.MixedHodge