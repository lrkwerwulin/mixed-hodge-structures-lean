import CodexAIGCNativeGodementHypercohomologyComputation
import CodexAIGCNativeGodementTotalExactFunctor
import CodexAIGCNativeAcyclicTermQuasiIsomorphisms
import CodexAIGCBoundedCochainComparisons

/-! Actual: actual bounded ΓTotGodement is a functor which
preserves quasi-isomorphisms. This uses Γ-acyclic total terms, not global
exactness of Γ. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory Comparison
variable (R : Type) [CommRing R] (X : TopCat)

def nativeGodementSectionsBoundedFunctor :
    CochainComplex.Plus (ModuleSheaf R X) ⥤ BoundedCochain (ModuleCat R) where
  obj C := {
    complex := ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj
      ((nativeBoundedGodementTotalFunctor R X).obj C).obj
    boundedBelow := by
      obtain ⟨N,hN⟩ := ((nativeBoundedGodementTotalFunctor R X).obj C).property
      letI := hN
      exact ⟨N, inferInstance⟩ }
  map g := ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
    ((nativeBoundedGodementTotalFunctor R X).map g).hom
  map_id C := by
    rw [CategoryTheory.Functor.map_id]
    change ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map (𝟙 _) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  map_comp g h := by
    rw [CategoryTheory.Functor.map_comp]
    change ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map (_ ≫ _) = _
    exact CategoryTheory.Functor.map_comp _ _ _

lemma nativeGodementSectionsBoundedFunctor_quasiIso
    {C D : CochainComplex.Plus (ModuleSheaf R X)} (g : C ⟶ D)
    (hg : (CochainComplex.Plus.quasiIso (ModuleSheaf R X)) g) :
    (BoundedCochain.quasiIso (ModuleCat R))
      ((nativeGodementSectionsBoundedFunctor R X).map g) := by
  letI : QuasiIso g.hom := hg
  letI : QuasiIso ((nativeBoundedGodementTotalFunctor R X).map g).hom := by
    let aC := (nativeBoundedGodementTotalAugmentation R X).app C
    let aD := (nativeBoundedGodementTotalAugmentation R X).app D
    have hn := congrArg (fun h : C ⟶ (nativeBoundedGodementTotalFunctor R X).obj D => h.hom)
      ((nativeBoundedGodementTotalAugmentation R X).naturality g)
    change g.hom ≫ aD.hom = aC.hom ≫ ((nativeBoundedGodementTotalFunctor R X).map g).hom at hn
    letI : QuasiIso (aC.hom ≫ ((nativeBoundedGodementTotalFunctor R X).map g).hom) := by
      rw [← hn]
      infer_instance
    exact quasiIso_of_comp_left aC.hom
      ((nativeBoundedGodementTotalFunctor R X).map g).hom
  exact nativeGlobalSections_map_quasiIso_of_acyclic_terms R X
    ((nativeBoundedGodementTotalFunctor R X).map g)
    (nativeBoundedGodementTotalTerm_acyclic R X C)
    (nativeBoundedGodementTotalTerm_acyclic R X D)

end CodexAIGC.MixedHodge.NativeModuleSheaves