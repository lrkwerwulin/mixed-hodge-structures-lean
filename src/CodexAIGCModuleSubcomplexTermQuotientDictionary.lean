import CodexAIGCModuleSubcomplexStepIsomorphisms
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-! Prepared, unverified: the actual term range of a categorical module
subcomplex is canonically its native carrier. The actual range subquotient
projection is a genuine surjective cokernel of the source inclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {K : Type} [Field K] {C : CochainComplex (ModuleCat.{0} K) ℤ}

def termSubquotientProjection (P Q : Subobject C) (_h : P ≤ Q) (i : ℤ) :
    (Q : CochainComplex (ModuleCat K) ℤ).X i →ₗ[K]
      GradedQuotient (termRange Q i) (termRange P i) :=
  (gradedClass (termRange Q i) (termRange P i)).comp (termRangeEquiv Q i).toLinearMap

lemma termSubquotientProjection_surjective (P Q : Subobject C) (h : P ≤ Q) (i : ℤ) :
    Function.Surjective (termSubquotientProjection P Q h i) :=
  ((relativeSubspace (termRange Q i) (termRange P i)).mkQ_surjective).comp
    (termRangeEquiv Q i).surjective

lemma termSubquotientProjection_exact (P Q : Subobject C) (h : P ≤ Q) (i : ℤ) :
    Function.Exact ((Subobject.ofLE P Q h).f i).hom
      (termSubquotientProjection P Q h i) := by
  apply LinearMap.exact_iff.mpr
  ext y
  constructor
  · intro hy
    change (relativeSubspace (termRange Q i) (termRange P i)).mkQ
      (termRangeEquiv Q i y) = 0 at hy
    have hm := (Submodule.Quotient.mk_eq_zero _).mp hy
    change (Q.arrow.f i).hom y ∈ termRange P i at hm
    obtain ⟨z, hz⟩ := hm
    refine ⟨z, ?_⟩
    apply ((ModuleCat.mono_iff_injective (Q.arrow.f i)).mp inferInstance)
    have hc := congrArg (fun t : (P : CochainComplex (ModuleCat K) ℤ) ⟶ C =>
      (t.f i).hom z) (Subobject.ofLE_arrow h)
    exact hc.trans hz
  · rintro ⟨z, rfl⟩
    change (relativeSubspace (termRange Q i) (termRange P i)).mkQ
      (termRangeEquiv Q i (((Subobject.ofLE P Q h).f i).hom z)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (Q.arrow.f i).hom (((Subobject.ofLE P Q h).f i).hom z) ∈ termRange P i
    refine ⟨z, ?_⟩
    have hc := congrArg (fun t : (P : CochainComplex (ModuleCat K) ℤ) ⟶ C =>
      (t.f i).hom z) (Subobject.ofLE_arrow h)
    exact hc.symm

def termSubquotientProjectionIsCokernel (P Q : Subobject C) (h : P ≤ Q) (i : ℤ) :
    IsColimit (CokernelCofork.ofπ
      (f := (Subobject.ofLE P Q h).f i)
      (ModuleCat.ofHom (termSubquotientProjection P Q h i))
      (by ext x; exact (termSubquotientProjection_exact P Q h i).apply_apply_eq_zero x)) :=
  ModuleCat.isColimitCokernelCofork _ _
    (termSubquotientProjection_exact P Q h i)
    (termSubquotientProjection_surjective P Q h i)

end CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations