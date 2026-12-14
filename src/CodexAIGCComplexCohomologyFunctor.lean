import Mathlib.Algebra.Homology.Functor

/-! An exact additive functor commutes with cohomology of actual complexes.
The isomorphism is mathlib's canonical short-complex homology comparison. -/
noncomputable section
universe u v u' v' w
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
  {ι : Type w} {c : ComplexShape ι}

def mappedCohomologyIso (H : HomologicalComplex C c) (n : ι) :
    ((F.mapHomologicalComplex c).obj H).homology n ≅ F.obj (H.homology n) :=
  (H.sc n).mapHomologyIso F

theorem mappedCohomologyIso_naturality {H J : HomologicalComplex C c}
    (f : H ⟶ J) (n : ι) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map f) n ≫
      (mappedCohomologyIso F J n).hom =
      (mappedCohomologyIso F H n).hom ≫ F.map (HomologicalComplex.homologyMap f n) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor C c n).map f) F

end CodexAIGC.MixedHodge
