import CodexAIGCFilteredKunnethClasses
import CodexAIGCUnfilteredCochainKunneth
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory HomologicalComplex
open scoped TensorProduct
variable {K : Type u} [Field K]
variable (C D : CochainComplex (ModuleCat.{u} K) ℤ)
variable (N M : ℤ) [C.IsStrictlyGE N] [D.IsStrictlyGE M]
def canonicalKunnethTermEquiv (n : ℤ) :
    (complex C D).homology n ≃ₗ[K]
      (complex (triviallyBifiltered C).cohomologyZeroComplex (triviallyBifiltered D).cohomologyZeroComplex).X n := by
  letI : (triviallyBifiltered C).complex.IsStrictlyGE N := ‹C.IsStrictlyGE N›
  letI : (triviallyBifiltered D).complex.IsStrictlyGE M := ‹D.IsStrictlyGE M›
  exact (triviallyBifiltered C).filteredKunnethTermEquiv (triviallyBifiltered D)
    (triviallyBifiltered_strict C) (triviallyBifiltered_strict D) N M n
theorem canonicalKunnethTermEquiv_tensorCycle (n i j : ℤ) (hij : i+j=n)
    (x : (triviallyBifiltered C).toWeightedCochainComplex.cochainCycles i)
    (y : (triviallyBifiltered D).toWeightedCochainComplex.cochainCycles j) :
    letI : (triviallyBifiltered C).complex.IsStrictlyGE N := ‹C.IsStrictlyGE N›
    letI : (triviallyBifiltered D).complex.IsStrictlyGE M := ‹D.IsStrictlyGE M›
    canonicalKunnethTermEquiv C D N M n
      (((triviallyBifiltered C).tensor (triviallyBifiltered D) N M).toWeightedCochainComplex.cohomologyProjection n
        ((triviallyBifiltered C).tensorCycle (triviallyBifiltered D) N M n i j hij x y)) =
    (ιTensorObj (triviallyBifiltered C).cohomologyZeroComplex (triviallyBifiltered D).cohomologyZeroComplex i j n hij).hom
      ((triviallyBifiltered C).toWeightedCochainComplex.cohomologyProjection i x ⊗ₜ[K]
        (triviallyBifiltered D).toWeightedCochainComplex.cohomologyProjection j y) := by
  letI : (triviallyBifiltered C).complex.IsStrictlyGE N := ‹C.IsStrictlyGE N›
  letI : (triviallyBifiltered D).complex.IsStrictlyGE M := ‹D.IsStrictlyGE M›
  exact (triviallyBifiltered C).filteredKunnethTermEquiv_tensorCycle (triviallyBifiltered D)
    (triviallyBifiltered_strict C) (triviallyBifiltered_strict D) N M n i j hij x y
local instance trivialC_GE : (triviallyBifiltered C).complex.IsStrictlyGE N := ‹C.IsStrictlyGE N›
local instance trivialD_GE : (triviallyBifiltered D).complex.IsStrictlyGE M := ‹D.IsStrictlyGE M›
theorem canonicalKunnethTermEquiv_unique (n : ℤ)
    (e : (complex C D).homology n →ₗ[K]
      (complex (triviallyBifiltered C).cohomologyZeroComplex (triviallyBifiltered D).cohomologyZeroComplex).X n)
    (h : ∀ (i j : ℤ) (hij : i+j=n)
      (x : (triviallyBifiltered C).toWeightedCochainComplex.cochainCycles i)
      (y : (triviallyBifiltered D).toWeightedCochainComplex.cochainCycles j),
      e (((triviallyBifiltered C).tensor (triviallyBifiltered D) N M).toWeightedCochainComplex.cohomologyProjection n
        ((triviallyBifiltered C).tensorCycle (triviallyBifiltered D) N M n i j hij x y)) =
      (ιTensorObj (triviallyBifiltered C).cohomologyZeroComplex (triviallyBifiltered D).cohomologyZeroComplex i j n hij).hom
        ((triviallyBifiltered C).toWeightedCochainComplex.cohomologyProjection i x ⊗ₜ[K]
          (triviallyBifiltered D).toWeightedCochainComplex.cohomologyProjection j y)) :
    e = (canonicalKunnethTermEquiv C D N M n).toLinearMap := by
  let E := canonicalKunnethTermEquiv C D N M n
  have he : e.comp E.symm.toLinearMap = LinearMap.id := by
    suffices hc : ModuleCat.ofHom (e.comp E.symm.toLinearMap) = ModuleCat.ofHom (LinearMap.id) by
      exact congrArg ModuleCat.Hom.hom hc
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      obtain ⟨x,rfl⟩ := (triviallyBifiltered C).toWeightedCochainComplex.cohomologyProjection_surjective i a
      obtain ⟨y,rfl⟩ := (triviallyBifiltered D).toWeightedCochainComplex.cohomologyProjection_surjective j b
      change e (E.symm ((ιTensorObj (triviallyBifiltered C).cohomologyZeroComplex
        (triviallyBifiltered D).cohomologyZeroComplex i j n hij).hom
        ((triviallyBifiltered C).toWeightedCochainComplex.cohomologyProjection i x ⊗ₜ[K]
          (triviallyBifiltered D).toWeightedCochainComplex.cohomologyProjection j y))) = _
      rw [← canonicalKunnethTermEquiv_tensorCycle C D N M n i j hij x y]
      change e (E.symm (E _)) = _
      rw [LinearEquiv.symm_apply_apply]
      exact h i j hij x y
    | add a b ha hb => simpa only [map_add] using congrArg₂ (·+·) ha hb
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun he (E x)
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,LinearMap.id_apply] using! hx
end CodexAIGC.MixedHodge.CochainTensor
