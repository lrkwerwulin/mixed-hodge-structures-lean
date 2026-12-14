import CodexAIGCCoefficientTateTensorNormalization

/-! The Hodge filtration on the actual Tate tensor module, normalized by
the chosen coefficient generator. No coefficient-module torsion is discarded. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge

section ScalarTensorSubspace
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

theorem tensorSubspace_map_rid (P : Submodule K M) :
    (tensorSubspace P (⊤ : Submodule K K)).map (TensorProduct.rid K M).toLinearMap = P := by
  apply le_antisymm
  · rintro y ⟨x, ⟨t, rfl⟩, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using P.zero_mem
    | add x y hx hy => simpa only [map_add] using P.add_mem hx hy
    | tmul x a =>
      change (a : K) • (x : M) ∈ P
      exact P.smul_mem a x.property
  · intro x hx
    refine ⟨x ⊗ₜ[K] 1, ⟨(⟨x, hx⟩ : P) ⊗ₜ[K] (⟨1, Submodule.mem_top⟩ : (⊤ : Submodule K K)), ?_⟩, ?_⟩
    · rfl
    · simp

theorem convolution_concentrated_map_rid (F : DecreasingFiltration K M) (r p : ℤ) :
    (⨆ a : ℤ, tensorSubspace (F.step a)
      (if p-a ≤ -r then (⊤ : Submodule K K) else ⊥)).map
        (TensorProduct.rid K M).toLinearMap = F.step (p+r) := by
  rw [Submodule.map_iSup]
  apply le_antisymm
  · refine iSup_le fun a => ?_
    by_cases h : p-a ≤ -r
    · rw [if_pos h, tensorSubspace_map_rid]
      exact F.antitone (by omega)
    · simp only [if_neg h, tensorSubspace_bot_right, Submodule.map_bot, bot_le]
  · have h : p-(p+r) ≤ -r := by omega
    apply le_iSup_of_le (p+r)
    rw [if_pos h, tensorSubspace_map_rid]

end ScalarTensorSubspace

namespace CoefficientTate
variable {R V : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
  [IsScalarTower R ℝ ℂ] [AddCommGroup V] [Module R V] [Module.Finite R V]

omit [Module.Finite R V] in
theorem coefficientComplexEquiv_hodge_step (r p : ℤ)
    (hR : Function.Injective (algebraMap R ℂ)) :
    ((TateComplexLattice.hodge R r).hodge.step p).map
      (coefficientComplexEquiv r hR).toLinearMap =
        (if p ≤ -r then (⊤ : Submodule ℂ ℂ) else ⊥) := by
  rw [TateComplexLattice.hodge_step]
  by_cases hp : p ≤ -r
  · simp only [hp, if_true, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (coefficientComplexEquiv r hR).surjective
  · simp only [hp, if_false, Submodule.map_bot]

/-- Literal Definition 2.3: the Tate tensor filtration is F^(p+r) after basis normalization. -/
theorem twist_hodge_step (H : CoefficientHodgeStructure R V) (r p : ℤ)
    (hR : Function.Injective (algebraMap R ℂ)) :
    ((twist H r).hodge.step p).map (complexEquiv r hR).toLinearMap = H.hodge.step (p+r) := by
  rw [show (twist H r).hodge.step p =
      (H.tensor (TateComplexLattice.hodge R r)).hodge.step p from rfl,
    CoefficientTensor.native_hodge_step, ← Submodule.map_comp]
  rw [complexEquiv_comp_tensorSymm, Submodule.map_comp, Submodule.map_iSup]
  simp only [tensorSubspace_map_eq, Submodule.map_id, coefficientComplexEquiv_hodge_step]
  exact convolution_concentrated_map_rid H.hodge r p

/-- The same formula uses the actual scalar extension of the original coefficient-basis map. -/
theorem twist_hodge_step_baseChange (H : CoefficientHodgeStructure R V) (r p : ℤ)
    (hR : Function.Injective (algebraMap R ℂ)) :
    ((twist H r).hodge.step p).map ((basisEquiv r hR).toLinearMap.baseChange ℂ) =
      H.hodge.step (p+r) := by
  rw [show (basisEquiv (V := V) r hR).toLinearMap.baseChange ℂ =
      ((basisEquiv (V := V) r hR).baseChange R ℂ).toLinearMap from rfl,
    basisEquiv_baseChange]
  exact twist_hodge_step H r p hR

end CoefficientTate
end CodexAIGC.MixedHodge
