import CodexAIGCModuleSubcomplexFiltrationRealization
import CodexAIGCExactFunctorComplexSubobjects

/-! Prepared, unverified: actual subcomplex arrow squares induce the
term-range filtration maps needed for the Godement weighted functor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
open CategoryTheory HomologicalComplex ExactFunctorFiltrations
variable {K : Type} [Field K]
  {C D : CochainComplex (ModuleCat K) ℤ}

lemma termRange_map_le_of_arrow_square (P : Subobject C) (Q : Subobject D)
    (g : C ⟶ D) (h : (P : CochainComplex (ModuleCat K) ℤ) ⟶ Q)
    (hh : h ≫ Q.arrow = P.arrow ≫ g) (i : ℤ) :
    (termRange P i).map (g.f i).hom ≤ termRange Q i := by
  rintro _ ⟨x, ⟨v, rfl⟩, rfl⟩
  refine ⟨(h.f i).hom v, ?_⟩
  have hs := congrArg (fun a => (a.f i).hom v) hh
  simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply] using hs

lemma mappedTermRange_map_le_of_arrow_square
    {A : Type*} [Category A]
    (F : A ⥤ CochainComplex (ModuleCat K) ℤ) [F.PreservesMonomorphisms]
    {V W : A} (P : Subobject V) (Q : Subobject W) (g : V ⟶ W)
    (h : (P : A) ⟶ Q) (hh : h ≫ Q.arrow = P.arrow ≫ g) (i : ℤ) :
    (termRange (mappedSubobject F P) i).map ((F.map g).f i).hom ≤
      termRange (mappedSubobject F Q) i := by
  let a := (mappedSubobjectIso F P).hom ≫ F.map h ≫ (mappedSubobjectIso F Q).inv
  apply termRange_map_le_of_arrow_square _ _ _ a
  dsimp only [a]
  rw [Category.assoc, Category.assoc, mappedSubobjectIso_inv_arrow,
    ← CategoryTheory.Functor.map_comp, hh, CategoryTheory.Functor.map_comp,
    ← Category.assoc, mappedSubobjectIso_hom_arrow]

end CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
