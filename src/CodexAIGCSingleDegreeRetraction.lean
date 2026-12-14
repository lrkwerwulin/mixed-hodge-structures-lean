import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.SingleDegreeRetraction

theorem exists_retraction {A B : Type*} [Category A] [Abelian A] [Category B] [Abelian B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms] (M : B) (N : A)
    (c : M ⟶ F.obj N) (rho : F.obj N ⟶ M) (hr : c ≫ rho = 𝟙 M)
    (u : (single B (.up ℤ) 0).obj M ⟶
      (F.mapHomologicalComplex (.up ℤ)).obj ((single A (.up ℤ) 0).obj N))
    (hu : u.f 0 = (singleObjXSelf (.up ℤ) 0 M).hom ≫ c ≫
      F.map (singleObjXSelf (.up ℤ) 0 N).inv) :
    ∃ r, u ≫ r = 𝟙 _ := by
  let C := (F.mapHomologicalComplex (.up ℤ)).obj ((single A (.up ℤ) 0).obj N)
  let a := singleObjXSelf (.up ℤ) 0 N
  let b := singleObjXSelf (.up ℤ) 0 M
  let r0 : C.X 0 ⟶ M := F.map a.hom ≫ rho
  have hz (i : ℤ) (hi : i ≠ 0) : IsZero (C.X i) :=
    F.map_isZero (isZero_single_obj_X (.up ℤ) 0 N i hi)
  let r : C ⟶ (single B (.up ℤ) 0).obj M :=
    mkHomToSingle r0 (by
      intro i hi
      have hi' : i+1 = (0 : ℤ) := hi
      exact (hz i (by omega)).eq_of_src _ _)
  refine ⟨r,?_⟩
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst i
    have ha : F.map a.inv ≫ F.map a.hom = 𝟙 _ := by
      rw [← F.map_comp,Iso.inv_hom_id,F.map_id]
    simp only [HomologicalComplex.comp_f,HomologicalComplex.id_f,hu,r,mkHomToSingle_f,r0]
    change (b.hom ≫ c ≫ F.map a.inv) ≫ (F.map a.hom ≫ rho) ≫ b.inv = 𝟙 _
    simp only [Category.assoc,reassoc_of% ha,Category.id_comp,reassoc_of% hr]
    exact b.hom_inv_id
  · exact (isZero_single_obj_X (.up ℤ) 0 M i hi).eq_of_src _ _

end CodexAIGC.SingleDegreeRetraction
