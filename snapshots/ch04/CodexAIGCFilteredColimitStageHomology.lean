import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.FunctorCategory

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.FilteredColimitStageHomology

/-- Backport of the degreewise colimit lemma in AxiomMath/Stacks,
`StacksFrontier/Homology/KFlat/Flat.lean`, commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`. -/
theorem preservesColimit_onComplexes {A B J I : Type*} [Category* A] [Category* B]
    [Category* J] [HasZeroMorphisms A] [HasZeroMorphisms B] {c : ComplexShape I}
    [HasColimitsOfShape J A] (D : J ⥤ HomologicalComplex A c)
    (G : A ⥤ B) [G.PreservesZeroMorphisms] [PreservesColimitsOfShape J G] :
    PreservesColimit D (G.mapHomologicalComplex c) := by
  apply preservesColimit_of_preserves_colimit_cocone (colimit.isColimit D)
  refine HomologicalComplex.isColimitOfEval _ _ (fun i => ?_)
  exact isColimitOfPreserves (HomologicalComplex.eval A c i ⋙ G) (colimit.isColimit D)

section

variable {A J I : Type*} [Category* A] [Category* J] [Abelian A] {c : ComplexShape I}
variable (D : J ⥤ HomologicalComplex A c) (n : I)

private def diagramDifferential (i j : I) :
    D ⋙ HomologicalComplex.eval A c i ⟶ D ⋙ HomologicalComplex.eval A c j where
  app s := (D.obj s).d i j
  naturality := fun _ _ u => (D.map u).comm i j

private def diagramShortComplex : ShortComplex (J ⥤ A) :=
  ShortComplex.mk (diagramDifferential D (c.prev n) n) (diagramDifferential D n (c.next n))
    (by ext j; exact (D.obj j).d_comp_d _ _ _)

private abbrev E (j : J) := (evaluation J A).obj j

private def homologyDiagramIso :
    D ⋙ homologyFunctor A c n ≅ (diagramShortComplex D n).homology := by
  let S := diagramShortComplex D n
  refine NatIso.ofComponents (fun j => S.mapHomologyIso (E j)) ?_
  intro j k u
  change ShortComplex.homologyMap (S.mapNatTrans ((evaluation J A).map u)) ≫
      (S.mapHomologyIso (E k)).hom =
    (S.mapHomologyIso (E j)).hom ≫ S.homology.map u
  rw [ShortComplex.homologyMap_mapNatTrans]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

variable [HasColimitsOfShape J A]

private def colimitInclusion (j : J) : E (A := A) j ⟶ (colim : (J ⥤ A) ⥤ A) where
  app Q := colimit.ι Q j
  naturality := fun _ _ f => (ι_colimMap f j).symm

private def colimitShortComplexIso :
    (colimit D).sc n ≅ (diagramShortComplex D n).map (colim : (J ⥤ A) ⥤ A) := by
  let e (i : I) := preservesColimitIso (HomologicalComplex.eval A c i) D
  have square (i j : I) : (colimit D).d i j ≫ (e j).hom =
      (e i).hom ≫ colim.map (diagramDifferential D i j) := by
    apply (isColimitOfPreserves (HomologicalComplex.eval A c i) (colimit.isColimit D)).hom_ext
    intro s
    change (colimit.ι D s).f i ≫ (colimit D).d i j ≫ (e j).hom =
      (colimit.ι D s).f i ≫ (e i).hom ≫ colim.map (diagramDifferential D i j)
    have he (k : I) : (colimit.ι D s).f k ≫ (e k).hom = colimit.ι (D ⋙ HomologicalComplex.eval A c k) s :=
      ι_preservesColimitIso_hom (HomologicalComplex.eval A c k) D s
    rw [← Category.assoc, (colimit.ι D s).comm, Category.assoc, he,
      ← Category.assoc, he]
    exact (ι_colimMap (diagramDifferential D i j) s).symm
  exact ShortComplex.isoMk (e (c.prev n)) (e n) (e (c.next n)) (square _ _).symm (square _ _).symm

variable [HasExactColimitsOfShape J A]

private def colimitHomologyIso :
    (colimit D).homology n ≅ colimit (diagramShortComplex D n).homology := by
  letI : (colim : (J ⥤ A) ⥤ A).PreservesHomology := Functor.preservesHomologyOfExact _
  exact (ShortComplex.homologyFunctor A).mapIso (colimitShortComplexIso D n) ≪≫
    (diagramShortComplex D n).mapHomologyIso colim

private theorem colimitHomologyIso_ι (j : J) :
    homologyMap (colimit.ι D j) n ≫ (colimitHomologyIso D n).hom =
      (homologyDiagramIso D n).hom.app j ≫ colimit.ι (diagramShortComplex D n).homology j := by
  let S := diagramShortComplex D n
  letI : (colim : (J ⥤ A) ⥤ A).PreservesHomology := Functor.preservesHomologyOfExact _
  let v := (shortComplexFunctor A c n).map (colimit.ι D j)
  let e := colimitShortComplexIso D n
  have h : v ≫ e.hom = S.mapNatTrans (colimitInclusion j) := by
    have hι (i : I) := ι_preservesColimitIso_hom (HomologicalComplex.eval A c i) D j
    apply ShortComplex.hom_ext
    · exact hι (c.prev n)
    · exact hι n
    · exact hι (c.next n)
  change ShortComplex.homologyMap v ≫
      ShortComplex.homologyMap e.hom ≫ (S.mapHomologyIso colim).hom =
    (S.mapHomologyIso (E j)).hom ≫ colimit.ι S.homology j
  rw [← Category.assoc, ← ShortComplex.homologyMap_comp, h, ShortComplex.homologyMap_mapNatTrans]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- Exact colimits of complexes preserve homology, with the original stage maps. -/
def homologyCoconeIsColimit :
    IsColimit ((homologyFunctor A c n).mapCocone (colimit.cocone D)) := by
  let S := diagramShortComplex D n
  let U := homologyDiagramIso D n
  let L := (Cocone.precompose U.hom).obj (colimit.cocone S.homology)
  have hL : IsColimit L :=
    (IsColimit.precomposeHomEquiv U (colimit.cocone S.homology)).symm (colimit.isColimit _)
  let e : (homologyFunctor A c n).mapCocone (colimit.cocone D) ≅ L :=
    Cocone.ext (colimitHomologyIso D n) (colimitHomologyIso_ι D n)
  exact hL.ofIsoColimit e.symm

end

#print axioms preservesColimit_onComplexes
#print axioms homologyCoconeIsColimit

end CodexAIGC.FilteredColimitStageHomology
