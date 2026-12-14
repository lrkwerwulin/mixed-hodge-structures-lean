import CodexAIGCFieldQuotientHodgeProducts

/-! Actual field quotient multiplication and its Hodge filtration.
Prepared source; compilation remains required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge
variable {K : Type} [Field K]
namespace FieldSymmetricPower
variable {V : Type*} [AddCommGroup V] [Module K V]

private def leftPermutation (n m : ℕ) (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl (Fin m))).trans finSumFinEquiv)
private def rightPermutation (n m : ℕ) (e : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (n+m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin n)) e).trans finSumFinEquiv)

private theorem append_left_perm (n m : ℕ) (e : Equiv.Perm (Fin n))
    (f : Fin n → V) (g : Fin m → V) :
    SymmetricPower.tprod K (Fin.append (fun i => f (e i)) g) =
      SymmetricPower.tprod K (Fin.append f g) := by
  have hh := SymmetricPower.tprod_equiv (R := K) (leftPermutation n m e) (Fin.append f g)
  convert hh using 2
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp [leftPermutation]

private theorem append_right_perm (n m : ℕ) (e : Equiv.Perm (Fin m))
    (f : Fin n → V) (g : Fin m → V) :
    SymmetricPower.tprod K (Fin.append f (fun i => g (e i))) =
      SymmetricPower.tprod K (Fin.append f g) := by
  have hh := SymmetricPower.tprod_equiv (R := K) (rightPermutation n m e) (Fin.append f g)
  convert hh using 2
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp [rightPermutation]

/-- Concatenation followed by the genuine symmetric quotient, before the two descents. -/
def rawMultiplication (n m : ℕ) : TensorPower K n V →ₗ[K]
    TensorPower K m V →ₗ[K] SymmetricPower K (Fin (n+m)) V :=
  (TensorProduct.mk K _ _).compr₂
    ((SymmetricPower.mk K (Fin (n+m)) V).comp
      (TensorPower.mulEquiv (R := K) (M := V) (n := n) (m := m)).toLinearMap)

@[simp] theorem rawMultiplication_tprod (n m : ℕ) (f : Fin n → V) (g : Fin m → V) :
    rawMultiplication n m (PiTensorProduct.tprod K f) (PiTensorProduct.tprod K g) =
      SymmetricPower.tprod K (Fin.append f g) := by
  change SymmetricPower.mk K (Fin (n+m)) V
    (TensorPower.mulEquiv ((PiTensorProduct.tprod K f) ⊗ₜ[K] PiTensorProduct.tprod K g)) = _
  rw [← TensorPower.gMul_def,TensorPower.tprod_mul_tprod]
  rfl

private theorem raw_right_invariant (n m : ℕ) (x : TensorPower K n V)
    (e : Equiv.Perm (Fin m)) (g : Fin m → V) :
    rawMultiplication n m x (PiTensorProduct.tprod K g) =
      rawMultiplication n m x (PiTensorProduct.tprod K (fun i => g (e i))) := by
  have hh : (rawMultiplication (V := V) n m).flip (PiTensorProduct.tprod K g) =
      (rawMultiplication n m).flip (PiTensorProduct.tprod K (fun i => g (e i))) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simpa only [LinearMap.flip_apply,LinearMap.compMultilinearMap_apply,rawMultiplication_tprod]
      using (append_right_perm n m e f g).symm
  exact LinearMap.congr_fun hh x

/-- First descent through the actual symmetric quotient of the second block. -/
def rightLift (n m : ℕ) (x : TensorPower K n V) :
    SymmetricPower K (Fin m) V →ₗ[K] SymmetricPower K (Fin (n+m)) V :=
  lift m (rawMultiplication n m x) (raw_right_invariant n m x)

private theorem symmetricMk_surjective (n : ℕ) :
    Function.Surjective (SymmetricPower.mk K (Fin n) V) :=
  LinearMap.range_eq_top.mp (SymmetricPower.range_mk K (Fin n) V)

/-- The first descent is still linear in the first block. -/
def rightLiftLinear (n m : ℕ) : TensorPower K n V →ₗ[K]
    SymmetricPower K (Fin m) V →ₗ[K] SymmetricPower K (Fin (n+m)) V where
  toFun := rightLift n m
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := symmetricMk_surjective m z
    simp only [rightLift,lift_mk,map_add,LinearMap.add_apply]
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := symmetricMk_surjective m z
    simp only [rightLift,lift_mk,map_smul,LinearMap.smul_apply,RingHom.id_apply]

private theorem rightLift_left_invariant (n m : ℕ) (e : Equiv.Perm (Fin n)) (f : Fin n → V) :
    rightLiftLinear n m (PiTensorProduct.tprod K f) =
      rightLiftLinear n m (PiTensorProduct.tprod K (fun i => f (e i))) := by
  have hh : rawMultiplication (V := V) n m (PiTensorProduct.tprod K f) =
      rawMultiplication n m (PiTensorProduct.tprod K (fun i => f (e i))) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro g
    simpa only [LinearMap.compMultilinearMap_apply,rawMultiplication_tprod]
      using (append_left_perm n m e f g).symm
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := symmetricMk_surjective m z
  change rightLift n m _ (SymmetricPower.mk K (Fin m) V v) =
    rightLift n m _ (SymmetricPower.mk K (Fin m) V v)
  simp only [rightLift,lift_mk]
  exact LinearMap.congr_fun hh v

/-- The actual homogeneous symmetric product, obtained through both quotient universal properties. -/
def multiplication (n m : ℕ) : SymmetricPower K (Fin n) V ⊗[K]
    SymmetricPower K (Fin m) V →ₗ[K] SymmetricPower K (Fin (n+m)) V :=
  TensorProduct.lift (lift n (rightLiftLinear n m) (rightLift_left_invariant n m))

@[simp] theorem multiplication_mk (n m : ℕ) (x : TensorPower K n V) (y : TensorPower K m V) :
    multiplication n m ((SymmetricPower.mk K (Fin n) V x) ⊗ₜ[K]
      (SymmetricPower.mk K (Fin m) V y)) = rawMultiplication n m x y := by
  simp only [multiplication,TensorProduct.lift.tmul,lift_mk]
  rfl

/-- Homogeneous symmetric multiplication really descends tensor concatenation. -/
theorem multiplication_projection (n m : ℕ) :
    (multiplication (V := V) n m).comp
      (TensorProduct.map (SymmetricPower.mk K (Fin n) V) (SymmetricPower.mk K (Fin m) V)) =
    (SymmetricPower.mk K (Fin (n+m)) V).comp
      (TensorPower.mulEquiv (R := K) (M := V) (n := n) (m := m)).toLinearMap := by
  apply TensorProduct.ext'
  intro x y
  simpa only [LinearMap.comp_apply,TensorProduct.map_tmul,multiplication_mk,LinearEquiv.coe_coe] using
    (show rawMultiplication n m x y = SymmetricPower.mk K (Fin (n+m)) V
      (TensorPower.mulEquiv (x ⊗ₜ[K] y)) from rfl)
end FieldSymmetricPower

variable [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

namespace FieldPureHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℤ}

/-- The actual symmetric-algebra homogeneous product is a pure morphism in every pair of degrees. -/
def symmetricPowerMultiplication (H : FieldPureHodgeStructure K V k) (n m : ℕ) :
    FieldPureHodgeMorphism ((H.symmetricPower n).tensor (H.symmetricPower m))
      ((H.symmetricPower (n+m)).reweight (by push_cast; ring)) where
  linear := FieldSymmetricPower.multiplication n m
  preserves := by
    intro p
    rw [reweight_hodge_step,field_quotient_tensor_hodge_step (H.tensorPower n) (H.tensorPower m)
      (H.symmetricPower n) (H.symmetricPower m) (SymmetricPower.mk K (Fin n) V)
      (SymmetricPower.mk K (Fin m) V) (H.symmetricPower_hodge_step n) (H.symmetricPower_hodge_step m),
      ← Submodule.map_comp,← LinearMap.baseChange_comp,
      FieldSymmetricPower.multiplication_projection,LinearMap.baseChange_comp,
      Submodule.map_comp,H.symmetricPower_hodge_step]
    exact Submodule.map_mono (H.tensorPowerMul_preserves n m p)
end FieldPureHodgeStructure
end CodexAIGC.MixedHodge