import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.ClosedSingleDegreeChainMap

theorem exists_map {A : Type*} [Category A] [Abelian A] (M : A)
    (C : CochainComplex A ℤ)
    (u : ((HomologicalComplex.single A (.up ℤ) 0).obj M).X 0 ⟶ C.X 0)
    (hu : u ≫ C.d 0 1 = 0) :
    ∃! f : (HomologicalComplex.single A (.up ℤ) 0).obj M ⟶ C, f.f 0 = u := by
  let e := HomologicalComplex.singleObjXSelf (.up ℤ) 0 M
  let f : (HomologicalComplex.single A (.up ℤ) 0).obj M ⟶ C :=
    HomologicalComplex.mkHomFromSingle (e.inv ≫ u) (by
      intro i hi
      have hi' : (0 : ℤ)+1 = i := hi
      subst i
      change (e.inv ≫ u) ≫ C.d 0 1 = 0
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun t => e.inv ≫ t) hu).trans (comp_zero)))
  have hf : f.f 0 = u := by simp [f,e]
  refine ⟨f,hf,?_⟩
  intro g hg
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n = 0
  · subst n
    exact hg.trans hf.symm
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n hn).eq_of_src _ _

end CodexAIGC.ClosedSingleDegreeChainMap
