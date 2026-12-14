import CodexAIGCContinuousConstantStalkAugmentationQuasiIso
import CodexAIGCNativeGodementStalkQuasiIsoReflection
import Mathlib.Topology.Sheaves.Sheafify

/-! The genuine sheafification unit induces an isomorphism of actual
stalk complexes, and its square with every cochain map is canonical. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open NativeGodement
variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M]

def coefficientSheafificationStalkUnitMap (x : M)
    (C : CochainComplex (TopCat.Presheaf (ModuleCat R) (TopCat.of M)) ℕ) :
    ((TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).mapHomologicalComplex (.up ℕ)).obj C ⟶
    ((godementStalkFunctor R (TopCat.of M) x).mapHomologicalComplex (.up ℕ)).obj
      (((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M))
        (ModuleCat R)).mapHomologicalComplex (.up ℕ)).obj C) where
  f n := (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).map
    (toSheafify (Opens.grothendieckTopology (TopCat.of M)) (C.X n))
  comm' i j _ := by
    change (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).map
      (toSheafify _ (C.X i)) ≫
      (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).map (sheafifyMap _ (C.d i j)) = _
    rw [← Functor.map_comp, ← toSheafify_naturality, Functor.map_comp]
    rfl

instance coefficientSheafificationStalkUnitMap_isIso (x : M)
    (C : CochainComplex (TopCat.Presheaf (ModuleCat R) (TopCat.of M)) ℕ) :
    IsIso (coefficientSheafificationStalkUnitMap R x C) := by
  letI (n : ℕ) : IsIso ((coefficientSheafificationStalkUnitMap R x C).f n) := by
    change IsIso ((TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).map
      (toSheafify (Opens.grothendieckTopology (TopCat.of M)) (C.X n)))
    exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
      (X := TopCat.of M) x (ModuleCat R) (C.X n)
  exact HomologicalComplex.Hom.isIso_of_components _

def coefficientSheafificationStalkComplexIso (x : M)
    (C : CochainComplex (TopCat.Presheaf (ModuleCat R) (TopCat.of M)) ℕ) :=
  asIso (coefficientSheafificationStalkUnitMap R x C)

lemma coefficientSheafificationStalkUnitMap_naturality (x : M)
    {C D : CochainComplex (TopCat.Presheaf (ModuleCat R) (TopCat.of M)) ℕ}
    (f : C ⟶ D) :
    ((TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).mapHomologicalComplex (.up ℕ)).map f ≫
      coefficientSheafificationStalkUnitMap R x D =
    coefficientSheafificationStalkUnitMap R x C ≫
      ((godementStalkFunctor R (TopCat.of M) x).mapHomologicalComplex (.up ℕ)).map
        (((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M))
          (ModuleCat R)).mapHomologicalComplex (.up ℕ)).map f) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).map (f.f n) ≫
    (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).map (toSheafify _ (D.X n)) =
    (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).map (toSheafify _ (C.X n)) ≫
      (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).map (sheafifyMap _ (f.f n))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).map
    (toSheafify_naturality (Opens.grothendieckTopology (TopCat.of M)) (f.f n))

end CodexAIGC.MixedHodge.ContinuousSingular


