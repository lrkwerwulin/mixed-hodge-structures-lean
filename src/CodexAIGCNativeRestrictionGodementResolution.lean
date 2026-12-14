import CodexAIGCNativeRestrictionGodementIterates

/-! Actual: actual natural coefficient restriction isomorphism
on whole Godement resolution complexes. Its chain law is derived from the
actual quotient and augmentation squares, not supplied as data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory NativeModuleSheaves NativeGodement
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma restrictGodementTermNatIso_differential (A : ModuleSheaf S X) (n : ℕ) :
    (restrict X f).map ((differential S X n).app A) ≫
      (restrictGodementTermNatIso X f (n+1)).hom.app A =
    (restrictGodementTermNatIso X f n).hom.app A ≫
      (differential R X n).app ((restrict X f).obj A) := by
  change (restrict X f).map (_ ≫ _) ≫ _ = _ ≫ (_ ≫ _)
  rw [Functor.map_comp, Category.assoc, restrictGodementIter_augmentation,
    ← Category.assoc, restrictGodementIter_projection, Category.assoc]

def restrictGodementResolutionIso (A : ModuleSheaf S X) :
    ((restrict X f).mapHomologicalComplex (.up ℕ)).obj ((resolutionFunctor S X).obj A) ≅
      (resolutionFunctor R X).obj ((restrict X f).obj A) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (restrictGodementTermNatIso X f n).app A) (by
      intro i j hij
      obtain rfl : j = i+1 := (show i+1=j from hij).symm
      simp only [Functor.mapHomologicalComplex_obj_d, resolutionFunctor_d]
      convert (restrictGodementTermNatIso_differential X f A i).symm using 1 <;> rfl)

def restrictGodementResolutionNatIso :
    resolutionFunctor S X ⋙ (restrict X f).mapHomologicalComplex (.up ℕ) ≅
      restrict X f ⋙ resolutionFunctor R X :=
  NatIso.ofComponents (fun A => restrictGodementResolutionIso X f A) (by
    intro A B g
    apply HomologicalComplex.Hom.ext
    funext n
    exact (restrictGodementTermNatIso X f n).hom.naturality g)

lemma restrictGodementResolutionIso_degreeZero_unit (A : ModuleSheaf S X) :
    (restrict X f).map ((augmentation S X).app A) ≫
      (restrictGodementResolutionIso X f A).hom.f 0 =
    (augmentation R X).app ((restrict X f).obj A) := by
  simp only [restrictGodementResolutionIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    restrictGodementTermNatIso, restrictGodementIterNatIso]
  convert restrictGodementDegreeZeroIso_augmentation X f A using 1;
    simp [degreeFunctor, quotientIterFunctor, restrictGodementDegreeZeroNatIso]

end CodexAIGC.MixedHodge.NativeSheafCoefficients