import CodexAIGCModuleSubcomplexFiltrationMaps
import CodexAIGCSubobjectNaturalIsoTransport
import CodexAIGCBoundedWeightedRestriction

/-! Actual: actual selected term ranges have their native
arrow-range dictionary, commute with coefficient restriction, and transport
through genuine natural isomorphisms. No exactness or compatibility output
is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
open CategoryTheory HomologicalComplex ExactFunctorFiltrations
variable {K S : Type} [Field K] [Field S]

lemma mappedTermRange_eq_range {A : Type*} [Category A]
    (F : A ⥤ CochainComplex (ModuleCat K) ℤ) [F.PreservesMonomorphisms]
    {V : A} (P : Subobject V) (i : ℤ) :
    termRange (mappedSubobject F P) i = LinearMap.range ((F.map P.arrow).f i).hom := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨((mappedSubobjectIso F P).hom.f i).hom v, ?_⟩
    exact congrArg (fun g => (g.f i).hom v) (mappedSubobjectIso_hom_arrow F P)
  · rintro ⟨v, rfl⟩
    refine ⟨((mappedSubobjectIso F P).inv.f i).hom v, ?_⟩
    exact congrArg (fun g => (g.f i).hom v) (mappedSubobjectIso_inv_arrow F P)

lemma mappedTermRange_restrict (f : K →+* S)
    {C : CochainComplex (ModuleCat S) ℤ} (P : Subobject C) (i : ℤ) :
    ∀ x, x ∈ termRange (mappedSubobject
      ((ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ)) P) i ↔
        x ∈ termRange P i := by
  intro x
  rw [mappedTermRange_eq_range]
  rfl

lemma mappedTermRange_naturalIso_map_le {A : Type*} [Category A]
    {F G : A ⥤ CochainComplex (ModuleCat K) ℤ}
    [F.PreservesMonomorphisms] [G.PreservesMonomorphisms]
    (e : F ≅ G) {V : A} (P : Subobject V) (i : ℤ) :
    (termRange (mappedSubobject F P) i).map ((e.app V).hom.f i).hom ≤
      termRange (mappedSubobject G P) i := by
  let h := (mappedSubobjectIso F P).hom ≫ (e.app (P : A)).hom ≫
    (mappedSubobjectIso G P).inv
  apply termRange_map_le_of_arrow_square _ _ _ h
  have hn : (e.app (P : A)).hom ≫ G.map P.arrow =
      F.map P.arrow ≫ (e.app V).hom := (e.hom.naturality P.arrow).symm
  dsimp only [h]
  rw [Category.assoc, Category.assoc, mappedSubobjectIso_inv_arrow]
  exact Eq.trans (congrArg (fun m => (mappedSubobjectIso F P).hom ≫ m) hn)
    (Eq.trans (Category.assoc _ _ _).symm
      (congrArg (fun m => m ≫ (e.app V).hom) (mappedSubobjectIso_hom_arrow F P)))

lemma mappedTermRange_naturalIso_map_eq {A : Type*} [Category A]
    {F G : A ⥤ CochainComplex (ModuleCat K) ℤ}
    [F.PreservesMonomorphisms] [G.PreservesMonomorphisms]
    (e : F ≅ G) {V : A} (P : Subobject V) (i : ℤ) :
    (termRange (mappedSubobject F P) i).map ((e.app V).hom.f i).hom =
      termRange (mappedSubobject G P) i := by
  apply le_antisymm (mappedTermRange_naturalIso_map_le e P i)
  intro x hx
  have hh := mappedTermRange_naturalIso_map_le e.symm P i
    (show ((e.app V).inv.f i).hom x ∈
      (termRange (mappedSubobject G P) i).map ((e.app V).inv.f i).hom from
        ⟨x, hx, rfl⟩)
  refine ⟨((e.app V).inv.f i).hom x, hh, ?_⟩
  have hi := congrArg (fun g => (g.f i).hom x) (e.app V).inv_hom_id
  simpa only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    id_f, ModuleCat.hom_id, LinearMap.id_apply] using hi

end CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
