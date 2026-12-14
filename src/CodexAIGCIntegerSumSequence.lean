import CodexAIGCIntegerTensorTerms
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
open CategoryTheory
open scoped DirectSum

def integerSumInclusion : InfiniteIntegerTerm →ₗ[ℤ] InfiniteRationalTerm :=
  DirectSum.lmap (fun _ : ℕ => integerInclusion)

def integerSumQuotient : InfiniteRationalTerm →ₗ[ℤ] InfiniteQuotientTerm :=
  DirectSum.lmap (fun _ : ℕ => integerLattice.mkQ)

theorem integerSum_exact : Function.Exact integerSumInclusion integerSumQuotient := by
  apply LinearMap.exact_iff.mpr
  unfold integerSumInclusion integerSumQuotient
  rw [DirectSum.ker_lmap,DirectSum.range_lmap]
  simp only [Submodule.ker_mkQ,integerLattice]

theorem integerSumInclusion_injective : Function.Injective integerSumInclusion :=
  (DirectSum.lmap_injective (fun _ : ℕ => integerInclusion)).mpr (fun _ => integerInclusion_injective)

theorem integerSumQuotient_surjective : Function.Surjective integerSumQuotient :=
  (DirectSum.lmap_surjective (fun _ : ℕ => integerLattice.mkQ)).mpr (fun _ => integerLattice.mkQ_surjective)

def integerSumSequence : ShortComplex (ModuleCat ℤ) :=
  ModuleCat.shortComplexOfCompEqZero integerSumInclusion integerSumQuotient
    integerSum_exact.linearMap_comp_eq_zero

theorem integerSumSequence_shortExact : integerSumSequence.ShortExact :=
  ModuleCat.shortComplex_shortExact _ integerSum_exact integerSumInclusion_injective
    integerSumQuotient_surjective
end CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
