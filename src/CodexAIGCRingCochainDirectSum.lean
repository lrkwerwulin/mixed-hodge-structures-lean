import CodexAIGCWeightedComplex
import Mathlib.Algebra.DirectSum.Module
noncomputable section
universe u
namespace CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic.RingDirectSum
open CategoryTheory
open scoped DirectSum
variable {K : Type u} [CommRing K] {I : Type u} [DecidableEq I]

def complex (C : I → CochainComplex (ModuleCat.{u} K) ℤ) :
    CochainComplex (ModuleCat.{u} K) ℤ where
  X n := ModuleCat.of K (⨁ i, C i |>.X n)
  d n m := ModuleCat.ofHom (DirectSum.lmap (fun i => (C i |>.d n m).hom))
  shape n m hnm := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    simp only [ModuleCat.hom_ofHom,ModuleCat.hom_zero,
      LinearMap.comp_apply,LinearMap.zero_apply,DirectSum.lmap_lof]
    rw [(C i).shape n m hnm]
    simp
  d_comp_d' n m l _ _ := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    simp only [ModuleCat.hom_comp,ModuleCat.hom_ofHom,ModuleCat.hom_zero,
      LinearMap.comp_apply,LinearMap.zero_apply,DirectSum.lmap_lof]
    have hz := congrArg (fun f => f.hom x) ((C i).d_comp_d n m l)
    simp only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_zero,LinearMap.zero_apply] at hz
    rw [hz]
    simp
end CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic.RingDirectSum
