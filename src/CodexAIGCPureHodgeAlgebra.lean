import CodexAIGCPureSymmetricExteriorPower
import Mathlib.RingTheory.GradedAlgebra.Basic

/-! Rational finite-dimensional graded pieces of Hodge algebras (Definition 2.3).
The algebra laws are the actual `DirectSum.GSemiring`/`GAlgebra` laws. Filtration
compatibility is the definition of a Hodge algebra; concrete tensor multiplication
will be proved compatible below. No integral or geometric algebra is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
open Complexification

/-- Actual multiplication of two homogeneous pieces, through the tensor universal map. -/
def gradedAlgebraMultiplication (A : ℕ → Type*) [∀ n,AddCommGroup (A n)]
    [∀ n,Module ℚ (A n)] [DirectSum.GSemiring A] [DirectSum.GAlgebra ℚ A]
    (n m : ℕ) : A n ⊗[ℚ] A m →ₗ[ℚ] A (n+m) :=
  TensorProduct.lift (DirectSum.gMulLHom ℚ A)

/-- The genuine graded unit sends a rational scalar to its multiple of the degree-zero unit. -/
def gradedAlgebraUnit (A : ℕ → Type*) [∀ n,AddCommGroup (A n)]
    [∀ n,Module ℚ (A n)] [DirectSum.GSemiring A] : ℚ →ₗ[ℚ] A 0 :=
  (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (GradedMonoid.GOne.one : A 0)

/-- A Hodge structure on an existing rational graded algebra, with its defining
multiplicative filtration compatibility. The graded pieces have weight `n*k`. -/
structure GradedPureHodgeAlgebra (A : ℕ → Type*) [∀ n,AddCommGroup (A n)]
    [∀ n,Module ℚ (A n)] [∀ n,FiniteDimensional ℚ (A n)]
    [DirectSum.GSemiring A] [DirectSum.GAlgebra ℚ A] (k : ℤ) where
  hodge : ∀ n,PureHodgeStructure (A n) ((n:ℤ)*k)
  multiplicative : ∀ n m p,
    (((hodge n).tensor (hodge m)).hodge.step p).map
      ((gradedAlgebraMultiplication A n m).baseChange ℂ) ≤ (hodge (n+m)).hodge.step p
  unital : ∀ p, ((rationalTate 0).hodge.step p).map
    ((gradedAlgebraUnit A).baseChange ℂ) ≤ (hodge 0).hodge.step p

namespace GradedPureHodgeAlgebra
variable {A : ℕ → Type*} [∀ n,AddCommGroup (A n)] [∀ n,Module ℚ (A n)]
  [∀ n,FiniteDimensional ℚ (A n)] [DirectSum.GSemiring A] [DirectSum.GAlgebra ℚ A]
  {k : ℤ}
/-- Actual homogeneous multiplication is a pure morphism, derived from the defining filtration law. -/
def multiplication (D : GradedPureHodgeAlgebra A k) (n m : ℕ) :
    PureHodgeMorphism ((D.hodge n).tensor (D.hodge m))
      ((D.hodge (n+m)).reweight (by push_cast; ring)) where
  linear := gradedAlgebraMultiplication A n m
  preserves := by
    intro p
    simpa only [PureHodgeStructure.reweight_hodge_step] using D.multiplicative n m p

/-- Actual degree-zero unit is a pure morphism. -/
def unit (D : GradedPureHodgeAlgebra A k) :
    PureHodgeMorphism (rationalTate 0) ((D.hodge 0).reweight (by simp)) where
  linear := gradedAlgebraUnit A
  preserves := by
    intro p
    simpa only [PureHodgeStructure.reweight_hodge_step] using D.unital p
end GradedPureHodgeAlgebra

section TensorMultiplication
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

omit [FiniteDimensional ℚ V] in
/-- Scalar extension of concatenation is concatenation of the actual complex factors. -/
theorem tensorPowerComplexificationEquiv_mul (n m : ℕ) :
    (tensorPowerComplexificationEquiv (V := V) (n+m)).toLinearMap.comp
      ((TensorPower.mulEquiv (R := ℚ) (M := V) (n := n) (m := m)).toLinearMap.baseChange ℂ) =
    (TensorPower.mulEquiv (R := ℂ) (M := Carrier V) (n := n) (m := m)).toLinearMap.comp
      ((TensorProduct.map (tensorPowerComplexificationEquiv n).toLinearMap
        (tensorPowerComplexificationEquiv m).toLinearMap).comp
          tensorComplexificationEquiv.toLinearMap) := by
  let L := (tensorPowerComplexificationEquiv (V := V) (n+m)).toLinearMap.comp
      ((TensorPower.mulEquiv (R := ℚ) (M := V) (n := n) (m := m)).toLinearMap.baseChange ℂ)
  let R := (TensorPower.mulEquiv (R := ℂ) (M := Carrier V) (n := n) (m := m)).toLinearMap.comp
      ((TensorProduct.map (tensorPowerComplexificationEquiv n).toLinearMap
        (tensorPowerComplexificationEquiv m).toLinearMap).comp
          tensorComplexificationEquiv.toLinearMap)
  apply TensorProduct.AlgebraTensorModule.ext
  intro z t
  let l := (L.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ _ z)
  let r := (R.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ _ z)
  have hh : l=r := by
    apply TensorProduct.ext
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro g
    change tensorPowerComplexificationEquiv (n+m)
      (z ⊗ₜ[ℚ] TensorPower.mulEquiv ((PiTensorProduct.tprod ℚ f) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ g)) =
      TensorPower.mulEquiv ((tensorPowerComplexificationEquiv n (z ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ f)) ⊗ₜ[ℂ]
        (tensorPowerComplexificationEquiv m ((1:ℂ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ g)))
    rw [← TensorPower.gMul_def,TensorPower.tprod_mul_tprod,
      tensorPowerComplexificationEquiv_tprod,tensorPowerComplexificationEquiv_tprod,
      tensorPowerComplexificationEquiv_tprod,one_smul,← TensorProduct.smul_tmul',map_smul,
      ← TensorPower.gMul_def,TensorPower.tprod_mul_tprod]
    congr 2
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  exact LinearMap.congr_fun hh t

/-- Actual complexified homogeneous multiplication, after the canonical tensor base change. -/
def tensorPowerMulComplex (n m : ℕ) : Carrier (TensorPower ℚ n V) ⊗[ℂ]
    Carrier (TensorPower ℚ m V) →ₗ[ℂ] Carrier (TensorPower ℚ (n+m) V) :=
  ((TensorPower.mulEquiv (R := ℚ) (M := V) (n := n) (m := m)).toLinearMap.baseChange ℂ).comp
    tensorComplexificationEquiv.symm.toLinearMap

omit [FiniteDimensional ℚ V] in
theorem tensorPowerMulComplex_tprod (n m : ℕ) (x : Fin n → Carrier V)
    (y : Fin m → Carrier V) :
    tensorPowerMulComplex n m
      (((tensorPowerComplexificationEquiv n).symm (PiTensorProduct.tprod ℂ x)) ⊗ₜ[ℂ]
        ((tensorPowerComplexificationEquiv m).symm (PiTensorProduct.tprod ℂ y))) =
      (tensorPowerComplexificationEquiv (n+m)).symm
        (PiTensorProduct.tprod ℂ (Fin.append x y)) := by
  unfold tensorPowerMulComplex
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  apply (tensorPowerComplexificationEquiv (V := V) (n+m)).injective
  rw [LinearEquiv.apply_symm_apply]
  have hh := LinearMap.congr_fun (tensorPowerComplexificationEquiv_mul (V := V) n m)
    (tensorComplexificationEquiv.symm
      (((tensorPowerComplexificationEquiv n).symm (PiTensorProduct.tprod ℂ x)) ⊗ₜ[ℂ]
        ((tensorPowerComplexificationEquiv m).symm (PiTensorProduct.tprod ℂ y))))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul] at hh
  simpa only [LinearMap.comp_apply,LinearEquiv.apply_symm_apply,TensorProduct.map_tmul,
    ← TensorPower.gMul_def,TensorPower.tprod_mul_tprod] using hh

namespace PureHodgeStructure
variable {k : ℤ}

theorem tensorPowerMul_multi_mem (H : PureHodgeStructure V k) (n m : ℕ)
    (r : Fin n → ℤ) (s : Fin m → ℤ)
    (x : Carrier (TensorPower ℚ n V)) (hx : x∈H.tensorPowerMultiComponent n r)
    (y : Carrier (TensorPower ℚ m V)) (hy : y∈H.tensorPowerMultiComponent m s) :
    tensorPowerMulComplex n m (x ⊗ₜ[ℂ] y) ∈
      (H.tensorPower (n+m)).hodge.step ((∑ i,r i)+(∑ j,s j)) := by
  obtain ⟨_,⟨u,rfl⟩,rfl⟩ := hx
  obtain ⟨_,⟨v,rfl⟩,rfl⟩ := hy
  induction u using PiTensorProduct.induction_on with
  | add u w hu hw =>
    simpa only [map_add,TensorProduct.add_tmul] using Submodule.add_mem _ hu hw
  | smul_tprod a f =>
    induction v using PiTensorProduct.induction_on with
    | add v w hv hw =>
      simpa only [map_add,TensorProduct.tmul_add] using Submodule.add_mem _ hv hw
    | smul_tprod b g =>
      simp only [map_smul,PiTensorProduct.mapIncl,PiTensorProduct.map_tprod,
        ← TensorProduct.smul_tmul',TensorProduct.tmul_smul]
      apply Submodule.smul_mem
      apply Submodule.smul_mem
      change tensorPowerMulComplex n m
        (((tensorPowerComplexificationEquiv n).symm (PiTensorProduct.tprod ℂ (fun i => (f i : Carrier V)))) ⊗ₜ[ℂ]
          ((tensorPowerComplexificationEquiv m).symm (PiTensorProduct.tprod ℂ (fun i => (g i : Carrier V))))) ∈ _
      rw [tensorPowerMulComplex_tprod]
      have ht := H.tensorPower_tprod_mem_hodge (n+m) (Fin.append r s)
        (Fin.append (fun i => (f i : Carrier V)) (fun i => (g i : Carrier V))) (by
          intro i
          refine Fin.addCases (fun i => ?_) (fun i => ?_) i
          · simpa using H.component_le_step _ _ (f i).property
          · simpa using H.component_le_step _ _ (g i).property)
      simpa [Fin.sum_univ_add] using ht

/-- The actual tensor-algebra concatenation preserves the actual Hodge filtration. -/
theorem tensorPowerMul_preserves (H : PureHodgeStructure V k) (n m : ℕ) (p : ℤ) :
    (((H.tensorPower n).tensor (H.tensorPower m)).hodge.step p).map
      ((TensorPower.mulEquiv (R := ℚ) (M := V) (n := n) (m := m)).toLinearMap.baseChange ℂ) ≤
      (H.tensorPower (n+m)).hodge.step p := by
  rw [tensor_hodge_step,Submodule.map_iSup]
  refine iSup_le fun a => ?_
  rw [← Submodule.map_comp]
  change (tensorSubspace ((H.tensorPower n).hodge.step a)
    ((H.tensorPower m).hodge.step (p-a))).map (tensorPowerMulComplex n m) ≤ _
  rw [H.tensorPower_hodge_step n a,H.tensorPower_hodge_step m (p-a),
    tensorSubspace_iSup_left,Submodule.map_iSup]
  refine iSup_le fun r => ?_
  rw [tensorSubspace_iSup_left,Submodule.map_iSup]
  refine iSup_le fun hr => ?_
  rw [tensorSubspace_iSup_right,Submodule.map_iSup]
  refine iSup_le fun s => ?_
  rw [tensorSubspace_iSup_right,Submodule.map_iSup]
  refine iSup_le fun hs => ?_
  rw [tensorSubspace,TensorProduct.range_mapIncl,Submodule.map_map₂]
  apply Submodule.map₂_le.mpr
  intro x hx y hy
  exact (H.tensorPower (n+m)).hodge.antitone (by omega)
    (H.tensorPowerMul_multi_mem n m r s x hx y hy)

/-- Concrete multiplication in the actual rational tensor algebra is a pure Hodge morphism. -/
def tensorPowerMultiplication (H : PureHodgeStructure V k) (n m : ℕ) :
    PureHodgeMorphism ((H.tensorPower n).tensor (H.tensorPower m))
      ((H.tensorPower (n+m)).reweight (by push_cast; ring)) where
  linear := (TensorPower.mulEquiv (R := ℚ) (M := V) (n := n) (m := m)).toLinearMap
  preserves := by
    intro p
    simpa only [reweight_hodge_step] using H.tensorPowerMul_preserves n m p

/-- The actual tensor-algebra unit is the degree-zero pure morphism from `Q(0)`. -/
def tensorPowerUnit (H : PureHodgeStructure V k) :
    PureHodgeMorphism (rationalTate 0) ((H.tensorPower 0).reweight (by simp)) where
  linear := (TensorPower.algebraMap₀ (R := ℚ) (M := V)).toLinearMap
  preserves := by
    intro p
    rw [reweight_hodge_step,tensorPower,reweight_hodge_step]
    change ((rationalTate 0).hodge.step p).map
      ((TensorPower.algebraMap₀ (R := ℚ) (M := V)).toLinearMap.baseChange ℂ) ≤
        ((rationalTate 0).hodge.step p).map _
    exact le_rfl

/-- The actual graded tensor algebra, with derived Hodge multiplication and unit compatibility. -/
def tensorAlgebra (H : PureHodgeStructure V k) :
    GradedPureHodgeAlgebra (fun n => TensorPower ℚ n V) k where
  hodge := H.tensorPower
  multiplicative := by
    intro n m p
    have he : gradedAlgebraMultiplication (fun n => TensorPower ℚ n V) n m =
        (TensorPower.mulEquiv (R := ℚ) (M := V) (n := n) (m := m)).toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      rfl
    rw [he]
    exact H.tensorPowerMul_preserves n m p
  unital := by
    intro p
    have he : gradedAlgebraUnit (fun n => TensorPower ℚ n V) =
        (TensorPower.algebraMap₀ (R := ℚ) (M := V)).toLinearMap := by
      apply LinearMap.ext
      intro r
      exact (TensorPower.algebraMap₀_eq_smul_one r).symm
    rw [he]
    simpa only [tensorPowerUnit,reweight_hodge_step,LinearEquiv.coe_coe] using (H.tensorPowerUnit.preserves p)
end PureHodgeStructure
end TensorMultiplication
end CodexAIGC.MixedHodge