import CodexAIGCFiberNeighborhoodRestriction
import CodexAIGCNormalizedConstantComposition

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.ProperBaseChange

variable (R : Type) [CommRing R]

private abbrev constantUnit {S T : TopCat} (f : S ⟶ T) :=
  Classical.choose (exists_constantDirectImageComplex R f)

private theorem constantUnit_comp {S T X : TopCat} (f : S ⟶ T) (g : T ⟶ X) :
    constantUnit R (f ≫ g) = constantUnit R g ≫
      directImageComplexMap R g (constantUnit R f) ≫
        (CodexAIGC.DirectImageComposition.complexIso R f g (constantComplex R S)).hom := by
  have h (A B : TopCat) (u : A ⟶ B) :=
    (Classical.choose_spec (exists_constantDirectImageUnit R u)).1
  have hc := CodexAIGC.NormalizedConstantComposition.sheaf_comp R f g
    (constantDirectImageUnit R f) (constantDirectImageUnit R g) (constantDirectImageUnit R (f ≫ g))
    (h S T f) (h T X g) (h S X (f ≫ g))
  exact CodexAIGC.NormalizedConstantComposition.complex_comp R f g
    (constantDirectImageUnit R f) (constantDirectImageUnit R g) (constantDirectImageUnit R (f ≫ g)) hc
    (constantUnit R f) (constantUnit R g) (constantUnit R (f ≫ g))
    (Classical.choose_spec (exists_constantDirectImageComplex R f)).1
    (Classical.choose_spec (exists_constantDirectImageComplex R g)).1
    (Classical.choose_spec (exists_constantDirectImageComplex R (f ≫ g))).1

private theorem constantUnit_postcomp_injective {S T : TopCat} (f : S ⟶ T)
    (D : CochainComplex (ModuleSheaf R S) ℤ) :
    Function.Injective (fun u : constantComplex R S ⟶ D =>
      constantUnit R f ≫ directImageComplexMap R f u) := by
  intro u v hv
  apply HomologicalComplex.hom_ext
  intro i
  let c := constantPullbackUnitComplex R f
  letI : IsIso c := constantPullbackUnitComplex_isIso R f
  let d := inv c
  letI : IsIso (d.f i) := by
    change IsIso ((HomologicalComplex.eval (ModuleSheaf R S) (.up ℤ) i).map d)
    infer_instance
  let e := sheafAdjunction R f
  let P := TopCat.Sheaf.pushforward (ModuleCat R) f
  have hcd : c.f i ≫ d.f i = 𝟙 _ :=
    congrArg (fun z => HomologicalComplex.Hom.f z i) (IsIso.hom_inv_id c)
  have hm (t : constantComplex R S ⟶ D) :
      (e.homEquiv ((constantComplex R T).X i) (D.X i)) (d.f i ≫ t.f i) =
        (constantUnit R f).f i ≫ P.map (t.f i) := by
    rw [e.homEquiv_unit]
    have hf : e.unit.app ((constantComplex R T).X i) =
        (constantUnit R f).f i ≫ P.map (c.f i) := (constantComplexUnit_factor R f i).symm
    rw [hf, Category.assoc, ← P.map_comp, ← Category.assoc, hcd, Category.id_comp]
  have hh : d.f i ≫ u.f i = d.f i ≫ v.f i := by
    apply (e.homEquiv ((constantComplex R T).X i) (D.X i)).injective
    rw [hm u, hm v]
    exact congrArg (fun z => HomologicalComplex.Hom.f z i) hv
  exact (cancel_epi (d.f i)).mp hh

variable {X : TopCat} (K : Set X) (U : OpenNeighborhood K)

/-- The restriction through an open neighborhood carries the chapter's
normalized constant augmentation to the normalized augmentation on the fiber. -/
theorem neighborhoodRestrictionComplex_constant :
    constantPullbackUnitComplex R U.val.inclusion' ≫
      neighborhoodRestrictionComplex R K U (constantComplex R X) =
    constantUnit R (toNeighborhood K U) ≫
      directImageComplexMap R (toNeighborhood K U)
        (constantPullbackUnitComplex R (subsetInclusion K)) := by
  let e := U.val.inclusion'
  let p := toNeighborhood K U
  let q := subsetInclusion K
  let E := TopCat.Sheaf.pushforward (ModuleCat R) e
  let P := TopCat.Sheaf.pushforward (ModuleCat R) p
  apply constantUnit_postcomp_injective R e
  apply HomologicalComplex.hom_ext
  intro i
  have hc := congrArg (fun z => HomologicalComplex.Hom.f z i) (constantUnit_comp R p e)
  simp only [HomologicalComplex.comp_f, CodexAIGC.DirectImageComposition.complexIso_hom_f,
    Category.comp_id] at hc
  change (constantUnit R q).f i = (constantUnit R e).f i ≫ E.map ((constantUnit R p).f i) at hc
  let b := (constantPullbackUnitComplex R q).f i
  let u := (constantPullbackUnitComplex R e).f i
  let g := neighborhoodRestrictionMap R K U ((constantComplex R X).X i)
  change (constantUnit R e).f i ≫ E.map (u ≫ g) =
    (constantUnit R e).f i ≫ E.map ((constantUnit R p).f i ≫ P.map b)
  rw [E.map_comp, E.map_comp, ← Category.assoc, ← Category.assoc,
    constantComplexUnit_factor R e, neighborhoodRestrictionMap_unit R K U, ← hc]
  exact (constantComplexUnit_factor R q i).symm

#print axioms neighborhoodRestrictionComplex_constant

end CodexAIGC.ProperBaseChange
