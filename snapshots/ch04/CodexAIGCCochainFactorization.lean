import Mathlib.Algebra.Homology.HomologicalComplexAbelian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.CochainFactorization

variable {A : Type*} [Category A] [Abelian A]
variable {K S L : CochainComplex A ℤ}

/-- A complex map factors uniquely through a subcomplex which coincides with the target
in every degree where the source does not vanish. -/
theorem exists_factor (f : K ⟶ L) (a : S ⟶ L) [Mono a]
    (h : ∀ i, IsZero (K.X i) ∨ IsIso (a.f i)) :
    ∃! g : K ⟶ S, g ≫ a = f := by
  classical
  let c (i : ℤ) : K.X i ⟶ S.X i :=
    if e : IsIso (a.f i) then
      letI := e
      f.f i ≫ inv (a.f i)
    else 0
  have hc (i : ℤ) : c i ≫ a.f i = f.f i := by
    by_cases e : IsIso (a.f i)
    · letI := e
      dsimp only [c]
      rw [dif_pos e, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · exact ((h i).resolve_right e).eq_of_src _ _
  let g : K ⟶ S :=
    { f := c
      comm' := by
        intro i j _
        haveI : Mono (a.f j) :=
          inferInstanceAs (Mono ((HomologicalComplex.eval A (ComplexShape.up ℤ) j).map a))
        apply (cancel_mono (a.f j)).mp
        change (c i ≫ S.d i j) ≫ a.f j = (K.d i j ≫ c j) ≫ a.f j
        calc
          _ = (c i ≫ a.f i) ≫ L.d i j := by
            simp only [Category.assoc, ← a.comm i j]
          _ = K.d i j ≫ f.f j := by rw [hc, f.comm]
          _ = _ := by rw [Category.assoc, hc] }
  have hg : g ≫ a = f := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact hc i
  exact ⟨g, hg, fun u hu => (cancel_mono a).mp (hu.trans hg.symm)⟩

end CodexAIGC.CochainFactorization

#print axioms CodexAIGC.CochainFactorization.exists_factor