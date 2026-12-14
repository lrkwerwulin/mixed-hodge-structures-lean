import CodexAIGCNativeGlobalSectionsReplacementConeExact
import CodexAIGCNativeHypercohomologyComputedMapNaturality

/-! Prepared, unverified: the actual first hypercohomology arrow is epi
when the actual replacement-cone homology vanishes. This is a generic
intermediate lemma; the Hodge application derives its vanishing separately. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeHypercohomology_map_epi_of_replacementCone_zero
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) (n : ℤ)
    (hz : IsZero ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n).obj
      (nativeGlobalSectionsReplacementTriangle R X f).obj₃)) :
    Epi ((nativeHypercohomologyFunctor R X n).map
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map f)) := by
  let g := ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
    (nativeReplacementChainMap R X f)
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n
  let q := HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)
  letI : Epi (H.map (q.map g)) := by
    change Epi (H.map (nativeGlobalSectionsReplacementTriangle R X f).mor₁)
    exact nativeGlobalSectionsReplacementTriangle_homology_epi R X f n hz
  have h := (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) n).hom.naturality g
  change H.map (q.map g) ≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) n).hom.app _ =
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) n).hom.app _ ≫
      HomologicalComplex.homologyMap g n at h
  letI : Epi (HomologicalComplex.homologyMap g n) := by
    have he : Epi ((HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) n).hom.app _ ≫
        HomologicalComplex.homologyMap g n) := by
      rw [← h]
      infer_instance
    letI := he
    exact epi_of_epi
      ((HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) n).hom.app _)
      (HomologicalComplex.homologyMap g n)
  have hm := nativeHypercohomologyComputedIso_naturality R X f n
  have he : Epi ((nativeHypercohomologyFunctor R X n).map
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map f) ≫
      (nativeHypercohomologyComputedIso R X L n).hom) := by
    rw [hm]
    infer_instance
  exact (epi_comp_iff_of_isIso _ (nativeHypercohomologyComputedIso R X L n).hom).mp he

end CodexAIGC.MixedHodge.NativeModuleSheaves
