import CodexAIGCFieldTensorPowers
import CodexAIGCFieldPureSubquotients
import CodexAIGCFieldMixedTensor
import CodexAIGCPureSymmetricExteriorPower
/-! Actual field-coefficient quotients; prepared sources require compilation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
variable {K : Type} [Field K]
namespace FieldSymmetricPower
variable {V N : Type*} [AddCommGroup V] [Module K V] [AddCommGroup N] [Module K N]

/-- Actual descent of a permutation-invariant linear map through mathlib's symmetric quotient. -/
def lift (n : ℕ) (f : TensorPower K n V →ₗ[K] N)
    (hf : ∀ (e : Equiv.Perm (Fin n)) (v : Fin n → V),
      f (PiTensorProduct.tprod K v) = f (PiTensorProduct.tprod K (fun i => v (e i)))) :
    SymmetricPower K (Fin n) V →ₗ[K] N := by
  let F : SymmetricPower K (Fin n) V →+ N := AddCon.lift
    (addConGen (SymmetricPower.Rel K (Fin n) V)) f.toAddMonoidHom (by
      intro x y h
      induction h with
      | of x y h =>
        cases h with
        | perm e v => exact hf e v
      | refl => rfl
      | symm h ih => exact ih.symm
      | trans hxy hyz ihxy ihyz => exact ihxy.trans ihyz
      | add hxy hzw ihxy ihzw =>
        apply (AddCon.ker_rel _).2
        simpa only [map_add] using congrArg₂ (·+·) ihxy ihzw)
  exact {
    toFun := F
    map_add' := F.map_add
    map_smul' := by
      intro r x
      refine AddCon.induction_on x ?_
      intro v
      change f (r • v) = r • f v
      exact f.map_smul r v }

@[simp] theorem lift_mk (n : ℕ) (f : TensorPower K n V →ₗ[K] N) (hf) (v : TensorPower K n V) :
    lift n f hf (SymmetricPower.mk K (Fin n) V v) = f v := rfl

/-- Actual rational permutation relation space. -/
def relations (n : ℕ) : Submodule K (TensorPower K n V) :=
  ⨆ e : Equiv.Perm (Fin n), LinearMap.range
    ((PiTensorProduct.reindex K (fun _ : Fin n => V) e).toLinearMap - LinearMap.id)

@[simp] theorem mk_comp_reindex (n : ℕ) (e : Equiv.Perm (Fin n)) :
    (SymmetricPower.mk K (Fin n) V).comp
      (PiTensorProduct.reindex K (fun _ : Fin n => V) e).toLinearMap =
      SymmetricPower.mk K (Fin n) V := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,PiTensorProduct.reindex_tprod]
  change SymmetricPower.tprod K (fun i => v (e.symm i)) = SymmetricPower.tprod K v
  exact SymmetricPower.tprod_equiv e.symm v

theorem relations_le_kernel (n : ℕ) :
    relations (K := K) (V := V) n ≤ LinearMap.ker (SymmetricPower.mk K (Fin n) V) := by
  refine iSup_le fun e => ?_
  rintro y ⟨x,rfl⟩
  change SymmetricPower.mk K (Fin n) V
    ((PiTensorProduct.reindex K (fun _ : Fin n => V) e) x - x)=0
  rw [map_sub]
  have h := LinearMap.congr_fun (mk_comp_reindex (V := V) n e) x
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,sub_eq_zero] using h

private theorem quotient_permutation_invariant (n : ℕ) :
    ∀ (e : Equiv.Perm (Fin n)) (v : Fin n → V),
      (relations (K := K) (V := V) n).mkQ (PiTensorProduct.tprod K v) =
        (relations (K := K) (V := V) n).mkQ (PiTensorProduct.tprod K (fun i => v (e i))) := by
  intro e v
  have hmem : (PiTensorProduct.reindex K (fun _ : Fin n => V) e.symm)
      (PiTensorProduct.tprod K v) - PiTensorProduct.tprod K v ∈ relations (K := K) (V := V) n :=
    (le_iSup (fun e : Equiv.Perm (Fin n) => LinearMap.range
      ((PiTensorProduct.reindex K (fun _ : Fin n => V) e).toLinearMap - LinearMap.id)) e.symm)
      ⟨PiTensorProduct.tprod K v,rfl⟩
  have hzero := (Submodule.Quotient.mk_eq_zero (p := relations (K := K) (V := V) n)).mpr hmem
  change (relations (K := K) (V := V) n).mkQ
    ((PiTensorProduct.reindex K (fun _ : Fin n => V) e.symm)
      (PiTensorProduct.tprod K v) - PiTensorProduct.tprod K v)=0 at hzero
  rw [map_sub,PiTensorProduct.reindex_tprod] at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- The actual mathlib symmetric quotient kills exactly the span of permutation differences. -/
theorem kernel_mk (n : ℕ) :
    LinearMap.ker (SymmetricPower.mk K (Fin n) V) = relations (K := K) (V := V) n := by
  apply le_antisymm
  · intro x hx
    let q := (relations (K := K) (V := V) n).mkQ
    let g := lift n q (quotient_permutation_invariant (V := V) n)
    have he : g (SymmetricPower.mk K (Fin n) V x)=q x := lift_mk n q _ x
    have hx0 : SymmetricPower.mk K (Fin n) V x=0 := hx
    have hqx : q x=0 := by rw [← he,hx0,map_zero]
    exact (Submodule.Quotient.mk_eq_zero (p := relations (K := K) (V := V) n)).mp hqx
  · exact relations_le_kernel n

end FieldSymmetricPower
variable [Algebra K ℂ]
namespace FieldSymmetricPower
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

instance finiteDimensional (n : ℕ) : FiniteDimensional K (SymmetricPower K (Fin n) V) :=
  FiniteDimensional.of_surjective (SymmetricPower.mk K (Fin n) V)
    (LinearMap.range_eq_top.mp (SymmetricPower.range_mk K (Fin n) V))

omit [FiniteDimensional K V] in
/-- Exact scalar extension identifies the actual complex symmetric quotient kernel. -/
theorem complex_kernel_mk (n : ℕ) :
    LinearMap.ker ((SymmetricPower.mk K (Fin n) V).baseChange ℂ) =
      ⨆ e : Equiv.Perm (Fin n),LinearMap.range
        (((PiTensorProduct.reindex K (fun _ : Fin n => V) e).toLinearMap-LinearMap.id).baseChange ℂ) := by
  rw [← field_kernel_embedding_range]
  change (LinearMap.ker (SymmetricPower.mk K (Fin n) V)).baseChange ℂ = _
  rw [kernel_mk,relations,FieldTensor.tensor_baseChange_iSup]
  apply iSup_congr
  intro e
  exact field_range_embedding_range _

end FieldSymmetricPower
end CodexAIGC.MixedHodge
