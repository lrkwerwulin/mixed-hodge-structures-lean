import CodexAIGCRationalCochainTensor
import CodexAIGCFiniteFamilyFiltration
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory HomologicalComplex
variable {K : Type u} [Field K]
abbrev complex (C D : CochainComplex (ModuleCat.{u} K) ℤ) := HomologicalComplex.tensorObj C D
abbrev inclusion (C D : CochainComplex (ModuleCat.{u} K) ℤ) (n i : ℤ) :=
  HomologicalComplex.ιTensorObj C D i (n-i) n (by omega)

/-- The actual tensor summands span the genuine mathlib total term. -/
theorem summands_span (C D : CochainComplex (ModuleCat.{u} K) ℤ) (n : ℤ) :
    (⨆ i : ℤ, LinearMap.range (inclusion C D n i).hom)=⊤ := by
  let P : Submodule K ((complex C D).X n) := ⨆ i : ℤ, LinearMap.range (inclusion C D n i).hom
  have hz : ModuleCat.ofHom P.mkQ=0 := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    change i+j=n at hij
    have hj : j=n-i := by omega
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change P.mkQ ((inclusion C D n i).hom x)=0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact (le_iSup (fun i : ℤ => LinearMap.range (inclusion C D n i).hom) i) ⟨x,rfl⟩
  have hl : P.mkQ=0 := congrArg ModuleCat.Hom.hom hz
  change P=⊤
  rw [← Submodule.ker_mkQ P,hl,LinearMap.ker_zero]

/-- Only finitely many actual tensor inclusions can be nonzero in a fixed total degree. -/
theorem inclusion_zero_outside (C D : CochainComplex (ModuleCat.{u} K) ℤ) (N M n i : ℤ)
    [C.IsStrictlyGE N] [D.IsStrictlyGE M] (hi : i ∉ Finset.Icc N (n-M)) :
    (inclusion C D n i).hom=0 := by
  have h : i<N ∨ n-i<M := by simp only [Finset.mem_Icc] at hi; omega
  rcases h with hi | hj
  · have hz := (MonoidalCategory.tensorRight (D.X (n-i))).map_isZero
      (C.isZero_of_isStrictlyGE N i hi)
    exact congrArg ModuleCat.Hom.hom (hz.eq_of_src (inclusion C D n i) 0)
  · have hz := (MonoidalCategory.tensorLeft (C.X i)).map_isZero
      (D.isZero_of_isStrictlyGE M (n-i) hj)
    exact congrArg ModuleCat.Hom.hom (hz.eq_of_src (inclusion C D n i) 0)
end CodexAIGC.MixedHodge.CochainTensor
