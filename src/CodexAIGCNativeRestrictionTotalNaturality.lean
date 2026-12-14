import CodexAIGCNativeRestrictionTotalComplexComparison

/-! Actual: naturality of the genuine restriction-total
comparison, proved on the canonical total inclusions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory Limits HomologicalComplex NativeModuleSheaves NativeGodement

variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma restrictTotalComplexIso_naturality
    {B D : HomologicalComplex₂ (ModuleSheaf S X) (.up ℤ) (.up ℤ)}
    [B.HasTotal (.up ℤ)] [D.HasTotal (.up ℤ)]
    [(restrictMappedBicomplex X f B).HasTotal (.up ℤ)]
    [(restrictMappedBicomplex X f D).HasTotal (.up ℤ)] (g : B ⟶ D) :
    ((restrict X f).mapHomologicalComplex (.up ℤ)).map
        (HomologicalComplex₂.total.map g (.up ℤ)) ≫
      (restrictTotalComplexIso X f D).hom =
    (restrictTotalComplexIso X f B).hom ≫
      HomologicalComplex₂.total.map
        (K := restrictMappedBicomplex X f B)
        (L := restrictMappedBicomplex X f D)
        ((((restrict X f).mapHomologicalComplex (.up ℤ)).mapHomologicalComplex
          (.up ℤ)).map g) (.up ℤ) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply restrictTotal_hom_ext X f B n
  intro i j hn
  change (restrict X f).map (B.ιTotal (.up ℤ) i j n hn) ≫
      (restrict X f).map ((HomologicalComplex₂.total.map g (.up ℤ)).f n) ≫
        (restrictTotalDegreeIso X f D n).hom =
    (restrict X f).map (B.ιTotal (.up ℤ) i j n hn) ≫
      (restrictTotalDegreeIso X f B n).hom ≫ _
  rw [← Category.assoc, ← Functor.map_comp, HomologicalComplex₂.ιTotal_map,
    Functor.map_comp, Category.assoc, restrictTotalDegreeIso_inclusion]
  rw [← Category.assoc, restrictTotalDegreeIso_inclusion,
    HomologicalComplex₂.ιTotal_map]
  rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients