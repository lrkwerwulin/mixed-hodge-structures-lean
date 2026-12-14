import CodexAIGCComplexCohomologyFunctor

/-! Canonical cohomology comparison is natural in the exact functor itself. -/
noncomputable section
universe u v u' v' w
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [F.PreservesHomology] [G.PreservesHomology]
  {ι : Type w} (c : ComplexShape ι)

theorem mappedCohomologyIso_natTrans (τ : F ⟶ G)
    (H : HomologicalComplex C c) (n : ι) :
    HomologicalComplex.homologyMap ((τ.mapHomologicalComplex c).app H) n =
      (mappedCohomologyIso F H n).hom ≫ τ.app (H.homology n) ≫
        (mappedCohomologyIso G H n).inv :=
  ShortComplex.homologyMap_mapNatTrans (H.sc n) τ

end CodexAIGC.MixedHodge
