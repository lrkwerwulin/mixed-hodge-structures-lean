import CodexAIGCProperFiberSections
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.CategoryTheory.Adjunction.Additive

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.ProperBaseChange

open CodexAIGC.MixedHodge.NativeModuleSheaves

variable {X Y : TopCat.{0}} (R : Type) [CommRing R]

abbrev stalkOfDirectImage (f : X ⟶ Y) (y : Y) :
    ModuleSheaf R X ⥤ ModuleCat R :=
  TopCat.Sheaf.pushforward (ModuleCat R) f ⋙ TopCat.Sheaf.forget (ModuleCat R) Y ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat R) y

abbrev sectionsOnFiber (f : X ⟶ Y) (y : Y) :
    ModuleSheaf R X ⥤ ModuleCat R :=
  TopCat.Sheaf.pullback (ModuleCat R) (subsetInclusion (fiber f y)) ⋙
    TopCat.Sheaf.forget (ModuleCat R) (TopCat.of (fiber f y)) ⋙
    (CategoryTheory.evaluation _ _).obj (op ⊤)

instance stalkOfDirectImage_additive (f : X ⟶ Y) (y : Y) : (stalkOfDirectImage R f y).Additive where
  map_add := by
    intro A B a b
    let G := TopCat.Presheaf.stalkFunctor (ModuleCat R) y
    change G.map (((TopCat.Sheaf.pushforward (ModuleCat R) f).map a).hom +
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).map b).hom) =
      G.map ((TopCat.Sheaf.pushforward (ModuleCat R) f).map a).hom +
      G.map ((TopCat.Sheaf.pushforward (ModuleCat R) f).map b).hom
    exact G.map_add


instance sectionsOnFiber_additive (f : X ⟶ Y) (y : Y) : (sectionsOnFiber R f y).Additive where
  map_add := by
    intro A B a b
    let j := subsetInclusion (fiber f y)
    let F : ModuleSheaf R X ⥤ ModuleSheaf R (TopCat.of (fiber f y)) :=
      TopCat.Sheaf.pullback (ModuleCat R) j
    let G : ModuleSheaf R (TopCat.of (fiber f y)) ⥤ ModuleSheaf R X :=
      TopCat.Sheaf.pushforward (ModuleCat R) j
    let e : F ⊣ G := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) j
    letI : G.Additive := ⟨by intros; rfl⟩
    letI : F.Additive := e.left_adjoint_additive
    exact congrArg (fun t => t.hom.app (op ⊤)) (F.map_add (f := a) (g := b))

/-- The underived base change comparison as a natural isomorphism. -/
def fiberSectionsNatIso [T2Space X] (f : X ⟶ Y) (y : Y)
    (hf : IsClosedMap f) (hK : IsCompact (fiber f y)) :
    stalkOfDirectImage R f y ≅ sectionsOnFiber R f y :=
  NatIso.ofComponents (fiberSectionsIso f y hf hK)
    (fun a => fiberSectionsIso_naturality f y hf hK a)

/-- Applying the normalized comparison degreewise identifies two
cochain complexes of modules before taking homology. -/
def fiberSectionsComplexIso [T2Space X] (f : X ⟶ Y) (y : Y)
    (hf : IsClosedMap f) (hK : IsCompact (fiber f y))
    (I : CochainComplex (ModuleSheaf R X) ℤ) :
    (((stalkOfDirectImage R f y).mapHomologicalComplex (.up ℤ)).obj I) ≅
      (((sectionsOnFiber R f y).mapHomologicalComplex (.up ℤ)).obj I) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (fiberSectionsNatIso R f y hf hK).app (I.X n))
    (fun n m _ => ((fiberSectionsNatIso R f y hf hK).hom.naturality (I.d n m)).symm)

@[reassoc]
theorem germ_comp_fiberSectionsComplexIso [T2Space X] (f : X ⟶ Y) (y : Y)
    (hf : IsClosedMap f) (hK : IsCompact (fiber f y))
    (I : CochainComplex (ModuleSheaf R X) ℤ)
    (n : ℤ) (V : Opens Y) (hy : y ∈ V) :
    TopCat.Presheaf.germ ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj (I.X n)).obj V y hy ≫
      (fiberSectionsComplexIso R f y hf hK I).hom.f n =
        restrictNeighborhoodSection (I.X n) (fiber f y) (preimageOpen f y V hy) :=
  germ_comp_fiberSectionsIso f y hf hK (I.X n) V hy

#print axioms fiberSectionsComplexIso
#print axioms germ_comp_fiberSectionsComplexIso

end CodexAIGC.ProperBaseChange
