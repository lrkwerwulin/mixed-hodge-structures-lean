import CodexAIGCCanonicalKunneth
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory HomologicalComplex
open scoped TensorProduct
variable {K : Type u} [Field K]
variable (C D : CochainComplex (ModuleCat.{u} K) ℤ)
variable (N M : ℤ) [C.IsStrictlyGE N] [D.IsStrictlyGE M]
local instance classExtTrivialC_GE : (triviallyBifiltered C).complex.IsStrictlyGE N := ‹C.IsStrictlyGE N›
local instance classExtTrivialD_GE : (triviallyBifiltered D).complex.IsStrictlyGE M := ‹D.IsStrictlyGE M›
theorem tensorCycleClasses_ext {V : Type u} [AddCommGroup V] [Module K V]
    (n : ℤ) (f g : (complex C D).homology n →ₗ[K] V)
    (h : ∀ (i j : ℤ) (hij : i+j=n)
      (x : (triviallyBifiltered C).toWeightedCochainComplex.cochainCycles i)
      (y : (triviallyBifiltered D).toWeightedCochainComplex.cochainCycles j),
      f (((triviallyBifiltered C).tensor (triviallyBifiltered D) N M).toWeightedCochainComplex.cohomologyProjection n
        ((triviallyBifiltered C).tensorCycle (triviallyBifiltered D) N M n i j hij x y)) =
      g (((triviallyBifiltered C).tensor (triviallyBifiltered D) N M).toWeightedCochainComplex.cohomologyProjection n
        ((triviallyBifiltered C).tensorCycle (triviallyBifiltered D) N M n i j hij x y))) : f=g := by
  let E := canonicalKunnethTermEquiv C D N M n
  have he : f.comp E.symm.toLinearMap=g.comp E.symm.toLinearMap := by
    suffices hc : ModuleCat.ofHom (f.comp E.symm.toLinearMap) =
        ModuleCat.ofHom (g.comp E.symm.toLinearMap) by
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
      change f (E.symm ((ιTensorObj (triviallyBifiltered C).cohomologyZeroComplex
        (triviallyBifiltered D).cohomologyZeroComplex i j n hij).hom
        ((triviallyBifiltered C).toWeightedCochainComplex.cohomologyProjection i x ⊗ₜ[K]
          (triviallyBifiltered D).toWeightedCochainComplex.cohomologyProjection j y))) =
        g (E.symm ((ιTensorObj (triviallyBifiltered C).cohomologyZeroComplex
          (triviallyBifiltered D).cohomologyZeroComplex i j n hij).hom
          ((triviallyBifiltered C).toWeightedCochainComplex.cohomologyProjection i x ⊗ₜ[K]
            (triviallyBifiltered D).toWeightedCochainComplex.cohomologyProjection j y)))
      rw [← canonicalKunnethTermEquiv_tensorCycle C D N M n i j hij x y]
      change f (E.symm (E _))=g (E.symm (E _))
      rw [LinearEquiv.symm_apply_apply]
      exact h i j hij x y
    | add a b ha hb => simpa only [map_add] using congrArg₂ (·+·) ha hb
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun he (E x)
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using! hx
end CodexAIGC.MixedHodge.CochainTensor
