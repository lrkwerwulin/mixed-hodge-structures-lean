import CodexAIGCComplexCohomologyFunctor
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.Whiskering

/-! Prepared, unverified: the actual exact-functor homology comparison
descends to the genuine homotopy category through its native quotient.
It is constructed from canonical short-complex comparisons, not chosen
isomorphisms between cohomology spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge
open CategoryTheory HomologicalComplex
universe u v u' v' w
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
  {ι : Type w} (c : ComplexShape ι)

def mappedCohomologyNatIso (n : ι) :
    F.mapHomologicalComplex c ⋙ homologyFunctor D c n ≅
      homologyFunctor C c n ⋙ F :=
  NatIso.ofComponents (fun K => mappedCohomologyIso F K n)
    (fun g => mappedCohomologyIso_naturality F g n)

def homotopyMappedCohomologyNatIso (n : ι) :
    F.mapHomotopyCategory c ⋙ HomotopyCategory.homologyFunctor D c n ≅
      HomotopyCategory.homologyFunctor C c n ⋙ F := by
  let Q := HomotopyCategory.quotient C c
  let Q' := HomotopyCategory.quotient D c
  let H := HomotopyCategory.homologyFunctor C c n
  let H' := HomotopyCategory.homologyFunctor D c n
  let e : Q ⋙ (F.mapHomotopyCategory c ⋙ H') ≅ Q ⋙ (H ⋙ F) :=
    (Functor.associator Q (F.mapHomotopyCategory c) H').symm ≪≫
      Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors c) H' ≪≫
      Functor.associator (F.mapHomologicalComplex c) Q' H' ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex c)
        (HomotopyCategory.homologyFunctorFactors D c n) ≪≫
      mappedCohomologyNatIso F c n ≪≫
      Functor.isoWhiskerRight (HomotopyCategory.homologyFunctorFactors C c n).symm F ≪≫
      Functor.associator Q H F
  exact Quotient.natIsoLift (homotopic C c) e

lemma homotopyMappedCohomologyNatIso_quotient (K : HomologicalComplex C c) (n : ι) :
    (homotopyMappedCohomologyNatIso F c n).app
        ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.homologyFunctor D c n).mapIso
          ((F.mapHomotopyCategoryFactors c).app K) ≪≫
        (HomotopyCategory.homologyFunctorFactors D c n).app
          ((F.mapHomologicalComplex c).obj K) ≪≫
        mappedCohomologyIso F K n ≪≫
        F.mapIso ((HomotopyCategory.homologyFunctorFactors C c n).app K).symm := by
  apply Iso.ext
  simp [homotopyMappedCohomologyNatIso, mappedCohomologyNatIso,
    Quotient.natIsoLift, Quotient.natTransLift, Functor.associator,
    Functor.isoWhiskerRight, Functor.isoWhiskerLeft]
  change (𝟙 _) ≫ ((HomotopyCategory.homologyFunctor D c n).map
    ((F.mapHomotopyCategoryFactors c).app K).hom ≫
    ((HomotopyCategory.homologyFunctorFactors D c n).app
      ((F.mapHomologicalComplex c).obj K)).hom ≫
    (mappedCohomologyIso F K n).hom ≫
    F.map ((HomotopyCategory.homologyFunctorFactors C c n).app K).inv) = _
  exact Category.id_comp _

end CodexAIGC.MixedHodge
