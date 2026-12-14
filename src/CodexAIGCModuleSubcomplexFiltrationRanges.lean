import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Subobject.Basic

/-! Prepared, unverified: actual module-valued subcomplexes determine
actual submodule ranges in each degree. Inclusion, differential stability,
zero and exhaustive bounds are proved from their actual arrows. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
variable {K : Type} [Field K] {C : CochainComplex (ModuleCat.{0} K) ℤ}

def termRange (P : Subobject C) (i : ℤ) : Submodule K (C.X i) :=
  LinearMap.range (P.arrow.f i).hom

lemma termRange_mono {P Q : Subobject C} (h : P ≤ Q) (i : ℤ) :
    termRange P i ≤ termRange Q i := by
  rintro x ⟨y,rfl⟩
  refine ⟨((Subobject.ofLE P Q h).f i).hom y,?_⟩
  have hc := congrArg (fun f : (P : CochainComplex (ModuleCat K) ℤ) ⟶ C =>
    (f.f i).hom y) (Subobject.ofLE_arrow h)
  simpa only [HomologicalComplex.comp_f,ModuleCat.hom_comp,LinearMap.comp_apply] using hc

lemma termRange_differential (P : Subobject C) (i j : ℤ) :
    (termRange P i).map (C.d i j).hom ≤ termRange P j := by
  rintro x ⟨v,⟨y,rfl⟩,rfl⟩
  refine ⟨(((P : CochainComplex (ModuleCat K) ℤ).d i j).hom y),?_⟩
  exact (congrArg (fun f : (P : CochainComplex (ModuleCat K) ℤ).X i ⟶ C.X j =>
    f.hom y) (P.arrow.comm i j)).symm

lemma termRange_eq_bot (P : Subobject C) (i : ℤ)
    (h : IsZero ((P : CochainComplex (ModuleCat K) ℤ).X i)) :
    termRange P i = ⊥ := by
  apply eq_bot_iff.mpr
  rintro x ⟨y,rfl⟩
  letI := ModuleCat.subsingleton_of_isZero h
  have hy : y = 0 := Subsingleton.elim _ _
  rw [hy,map_zero]
  exact Submodule.zero_mem _

lemma termRange_eq_top (P : Subobject C) (i : ℤ) [IsIso (P.arrow.f i)] :
    termRange P i = ⊤ :=
  LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective (P.arrow.f i)).mp
    inferInstance)

end CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
