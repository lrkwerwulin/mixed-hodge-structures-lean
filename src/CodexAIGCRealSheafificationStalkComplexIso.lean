import CodexAIGCRealPresheafStalkExactness
import CodexAIGCNativeGodementStalkQuasiIsoReflection
import Mathlib.Topology.Sheaves.Sheafify

/-! The genuine sheafification unit induces an isomorphism of actual
stalk complexes, and its square with every cochain map is canonical. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeGodement
variable {M : Type} [TopologicalSpace M]

def realSheafificationStalkUnitMap (x : M)
    (C : CochainComplex (TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) ℕ) :
    ((TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x).mapHomologicalComplex (.up ℕ)).obj C ⟶
    ((godementStalkFunctor ℝ (TopCat.of M) x).mapHomologicalComplex (.up ℕ)).obj
      (((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M))
        (ModuleCat ℝ)).mapHomologicalComplex (.up ℕ)).obj C) where
  f n := (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x).map
    (toSheafify (Opens.grothendieckTopology (TopCat.of M)) (C.X n))
  comm' i j hij := by
    change (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x).map
      (toSheafify _ (C.X i)) ≫
      (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x).map (sheafifyMap _ (C.d i j)) = _
    rw [← Functor.map_comp, ← toSheafify_naturality, Functor.map_comp]
    rfl

instance realSheafificationStalkUnitMap_isIso (x : M)
    (C : CochainComplex (TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) ℕ) :
    IsIso (realSheafificationStalkUnitMap x C) := by
  letI (n : ℕ) : IsIso ((realSheafificationStalkUnitMap x C).f n) := by
    change IsIso ((TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x).map
      (toSheafify (Opens.grothendieckTopology (TopCat.of M)) (C.X n)))
    exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
      (X := TopCat.of M) x (ModuleCat ℝ) (C.X n)
  exact HomologicalComplex.Hom.isIso_of_components _

def realSheafificationStalkComplexIso (x : M)
    (C : CochainComplex (TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) ℕ) :=
  asIso (realSheafificationStalkUnitMap x C)

lemma realSheafificationStalkUnitMap_naturality (x : M)
    {C D : CochainComplex (TopCat.Presheaf (ModuleCat ℝ) (TopCat.of M)) ℕ}
    (f : C ⟶ D) :
    ((TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x).mapHomologicalComplex (.up ℕ)).map f ≫
      realSheafificationStalkUnitMap x D =
    realSheafificationStalkUnitMap x C ≫
      ((godementStalkFunctor ℝ (TopCat.of M) x).mapHomologicalComplex (.up ℕ)).map
        (((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M))
          (ModuleCat ℝ)).mapHomologicalComplex (.up ℕ)).map f) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x).map (f.f n) ≫
    (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x).map (toSheafify _ (D.X n)) =
    (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x).map (toSheafify _ (C.X n)) ≫
      (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x).map (sheafifyMap _ (f.f n))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x).map
    (toSheafify_naturality (Opens.grothendieckTopology (TopCat.of M)) (f.f n))

end CodexAIGC.MixedHodge.SmoothSingular

