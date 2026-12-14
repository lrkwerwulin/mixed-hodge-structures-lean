import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Spectrum.Prime.Module

/-! Residue-field vanishing and the support of the cokernel in 0815.
The support argument uses the annihilator direction of Stacks 0BUR
as formalized in AxiomMath/Stacks, RingTheory/Support/Basic.lean. -/

noncomputable section
set_option autoImplicit false
open TensorProduct
open scoped TensorProduct

namespace CodexAIGC.Stacks

/-- Vanishing of a finite module at the contracted prime implies
vanishing at the given prime after actual tensor base change. -/
theorem notMem_support_baseChange_of_comap_notMem
    {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (q : PrimeSpectrum B)
    (h : PrimeSpectrum.comap (algebraMap A B) q ∉ Module.support A M) :
    q ∉ Module.support B (B ⊗[A] M) := by
  intro hq
  apply h
  apply Module.mem_support_iff_of_finite.mpr
  intro a ha
  have hba : algebraMap A B a ∈ Module.annihilator B (B ⊗[A] M) := by
    apply Module.mem_annihilator.mpr
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero]
    | tmul b m =>
      rw [IsScalarTower.algebraMap_smul B, ← TensorProduct.tmul_smul,
        Module.mem_annihilator.mp ha m, TensorProduct.tmul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  exact Module.annihilator_le_of_mem_support hq hba

/-- Surjectivity of the map on the residue field removes the prime
from the support of its actual range quotient. -/
theorem notMem_support_rangeQuotient_of_residue_surjective
    {A L M : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (q : PrimeSpectrum A) (f : L →ₗ[A] M)
    (hf : Function.Surjective (f.lTensor q.asIdeal.ResidueField)) :
    q ∉ Module.support A (M ⧸ f.range) := by
  let K := q.asIdeal.ResidueField
  let π := f.range.mkQ
  letI : Module.Finite A (M ⧸ f.range) :=
    Module.Finite.of_surjective π (Submodule.mkQ_surjective _)
  have hzero : Subsingleton (K ⊗[A] (M ⧸ f.range)) := by
    rw [subsingleton_iff_forall_eq 0]
    intro z
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective K (Submodule.mkQ_surjective f.range) z
    obtain ⟨x, rfl⟩ := hf y
    exact (lTensor_exact K f.exact_map_mkQ_range (Submodule.mkQ_surjective f.range)).apply_apply_eq_zero x
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  exact not_nontrivial_iff_subsingleton.mpr hzero

end CodexAIGC.Stacks

#print axioms CodexAIGC.Stacks.notMem_support_baseChange_of_comap_notMem
#print axioms CodexAIGC.Stacks.notMem_support_rangeQuotient_of_residue_surjective

