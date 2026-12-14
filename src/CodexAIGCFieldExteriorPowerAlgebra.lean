import CodexAIGCFieldSymmetricPowerAlgebra
/-! Actual field-coefficient quotients; prepared sources require compilation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
variable {K : Type} [Field K]
namespace FieldExteriorPower
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The genuine tensor-to-exterior-power quotient projection. -/
def mk (n : ℕ) : TensorPower K n V →ₗ[K] (⋀[K]^n V) :=
  PiTensorProduct.lift (exteriorPower.ιMulti K n).toMultilinearMap

@[simp] theorem mk_tprod (n : ℕ) (v : Fin n → V) :
    mk n (PiTensorProduct.tprod K v) = exteriorPower.ιMulti K n v :=
  PiTensorProduct.lift.tprod _

theorem mk_surjective (n : ℕ) : Function.Surjective (mk (K := K) (V := V) n) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← exteriorPower.ιMulti_span K n V]
  apply Submodule.span_le.mpr
  rintro y ⟨v,rfl⟩
  exact ⟨PiTensorProduct.tprod K v,mk_tprod n v⟩

abbrev SwapIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1≠ij.2}

/-- Genuine rational antisymmetry relation space. -/
def relations (n : ℕ) : Submodule K (TensorPower K n V) :=
  ⨆ ij : SwapIndex n,LinearMap.range
    ((PiTensorProduct.reindex K (fun _ : Fin n => V) (Equiv.swap ij.val.1 ij.val.2)).toLinearMap+
      LinearMap.id)

theorem mk_comp_swap_add (n : ℕ) (ij : SwapIndex n) :
    (mk (V := V) n).comp
      ((PiTensorProduct.reindex K (fun _ : Fin n => V) (Equiv.swap ij.val.1 ij.val.2)).toLinearMap+
        LinearMap.id) = 0 := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,LinearMap.add_apply,
    LinearMap.id_apply,map_add,LinearMap.zero_apply,LinearEquiv.coe_coe,PiTensorProduct.reindex_tprod,
    Equiv.symm_swap,mk_tprod]
  exact (exteriorPower.ιMulti K n).map_swap_add v ij.property

theorem relations_le_kernel (n : ℕ) :
    relations (K := K) (V := V) n ≤ LinearMap.ker (mk n) := by
  refine iSup_le fun ij => ?_
  rintro y ⟨x,rfl⟩
  exact LinearMap.congr_fun (mk_comp_swap_add (V := V) n ij) x

variable [CharZero K]

/-- The quotient by swap relations is genuinely alternating over the rational field. -/
def quotientAlternating (n : ℕ) : V [⋀^Fin n]→ₗ[K] (TensorPower K n V ⧸ relations (K := K) (V := V) n) where
  toMultilinearMap := (relations (K := K) (V := V) n).mkQ.compMultilinearMap (PiTensorProduct.tprod K)
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    let ij : SwapIndex n := ⟨(i,j),hij⟩
    have hmem : (PiTensorProduct.reindex K (fun _ : Fin n => V) (Equiv.swap i j))
        (PiTensorProduct.tprod K v)+PiTensorProduct.tprod K v ∈ relations n :=
      (le_iSup (fun ij : SwapIndex n => LinearMap.range
        ((PiTensorProduct.reindex K (fun _ : Fin n => V) (Equiv.swap ij.val.1 ij.val.2)).toLinearMap+
          LinearMap.id)) ij) ⟨PiTensorProduct.tprod K v,rfl⟩
    have he : (fun a => v (Equiv.swap i j a))=v := by
      funext a
      by_cases hai : a=i
      · subst a
        simp [hv]
      · by_cases haj : a=j
        · subst a
          simp [hv]
        · simp [Equiv.swap_apply_of_ne_of_ne hai haj]
    have hz := (Submodule.Quotient.mk_eq_zero (p := relations (K := K) (V := V) n)).mpr hmem
    change (relations (K := K) (V := V) n).mkQ
      ((PiTensorProduct.reindex K (fun _ : Fin n => V) (Equiv.swap i j))
        (PiTensorProduct.tprod K v)+PiTensorProduct.tprod K v)=0 at hz
    rw [map_add,PiTensorProduct.reindex_tprod,Equiv.symm_swap,he] at hz
    have hs : (2 : K) • (relations (K := K) (V := V) n).mkQ (PiTensorProduct.tprod K v)=0 := by
      simpa only [two_smul] using hz
    exact (smul_eq_zero.mp hs).resolve_left (by norm_num)

/-- The actual exterior quotient has precisely the rational antisymmetry relations as kernel. -/
theorem kernel_mk (n : ℕ) : LinearMap.ker (mk (V := V) n)=relations (K := K) (V := V) n := by
  apply le_antisymm
  · intro x hx
    let g := exteriorPower.alternatingMapLinearEquiv (quotientAlternating (K := K) (V := V) n)
    have hc : g.comp (mk n)=(relations (K := K) (V := V) n).mkQ := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro v
      simp [g,quotientAlternating]
    have he := LinearMap.congr_fun hc x
    have hx0 : mk n x=0 := hx
    have hqx : (relations (K := K) (V := V) n).mkQ x=0 := by
      rw [← he]
      simp [hx0]
    exact (Submodule.Quotient.mk_eq_zero (p := relations (K := K) (V := V) n)).mp hqx
  · exact relations_le_kernel n

end FieldExteriorPower
variable [Algebra K ℂ]
namespace FieldExteriorPower
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

instance finiteDimensional (n : ℕ) : FiniteDimensional K (⋀[K]^n V) :=
  FiniteDimensional.of_surjective (mk n) (mk_surjective n)

variable [CharZero K]

omit [FiniteDimensional K V] in
theorem complex_kernel_mk (n : ℕ) :
    LinearMap.ker ((mk (V := V) n).baseChange ℂ) =
      ⨆ ij : SwapIndex n,LinearMap.range
        (((PiTensorProduct.reindex K (fun _ : Fin n => V) (Equiv.swap ij.val.1 ij.val.2)).toLinearMap+
          LinearMap.id).baseChange ℂ) := by
  rw [← field_kernel_embedding_range]
  change (LinearMap.ker (mk (V := V) n)).baseChange ℂ = _
  rw [kernel_mk,relations,FieldTensor.tensor_baseChange_iSup]
  apply iSup_congr
  intro ij
  exact field_range_embedding_range _

end FieldExteriorPower
end CodexAIGC.MixedHodge
