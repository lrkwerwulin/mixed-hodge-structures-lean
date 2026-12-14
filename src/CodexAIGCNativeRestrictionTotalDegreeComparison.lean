import CodexAIGCNativeRestrictionIntegerGodement
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! Actual: degreewise comparison between restriction of the
actual signed total and the total of the restricted bicomplex. The
comparison uses the actual left adjoint restriction functor. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open NativeModuleSheaves NativeGodement

variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

abbrev RestrictionDiagonalIndex (n : ℤ) := {ij : ℤ × ℤ // ij.1+ij.2=n}

def restrictTotalDiagonal (B : HomologicalComplex₂ (ModuleSheaf S X) (.up ℤ) (.up ℤ))
    (n : ℤ) : Discrete (RestrictionDiagonalIndex n) ⥤ ModuleSheaf S X :=
  Discrete.functor (fun ij => (B.X ij.val.1).X ij.val.2)

def restrictMappedBicomplex 
    (B : HomologicalComplex₂ (ModuleSheaf S X) (.up ℤ) (.up ℤ)) :
    HomologicalComplex₂ (ModuleSheaf R X) (.up ℤ) (.up ℤ) :=
  (((restrict X f).mapHomologicalComplex (.up ℤ)).mapHomologicalComplex
    (.up ℤ)).obj B

def restrictMappedTotalDiagonal 
    (B : HomologicalComplex₂ (ModuleSheaf S X) (.up ℤ) (.up ℤ)) (n : ℤ) :
    Discrete (RestrictionDiagonalIndex n) ⥤ ModuleSheaf R X :=
  Discrete.functor (fun ij => ((restrictMappedBicomplex X f B).X ij.val.1).X ij.val.2)

def restrictTotalDiagonalIso 
    (B : HomologicalComplex₂ (ModuleSheaf S X) (.up ℤ) (.up ℤ)) (n : ℤ) :
    restrictTotalDiagonal X B n ⋙ restrict X f ≅
      restrictMappedTotalDiagonal X f B n :=
  Discrete.natIso (fun _ => Iso.refl _)

def restrictTotalDegreeIso 
    (B : HomologicalComplex₂ (ModuleSheaf S X) (.up ℤ) (.up ℤ))
    [hB : B.HasTotal (.up ℤ)] [hM : (restrictMappedBicomplex X f B).HasTotal (.up ℤ)] (n : ℤ) := by
  letI : HasColimit (restrictTotalDiagonal X B n) := hB n
  letI : HasColimit (restrictMappedTotalDiagonal X f B n) := hM n
  letI : HasColimit (restrictTotalDiagonal X B n ⋙ restrict X f) :=
    hasColimit_of_iso (restrictTotalDiagonalIso X f B n)
  exact preservesColimitIso (restrict X f) (restrictTotalDiagonal X B n) ≪≫
    HasColimit.isoOfNatIso (restrictTotalDiagonalIso X f B n)

@[reassoc] lemma restrictTotalDegreeIso_inclusion 
    (B : HomologicalComplex₂ (ModuleSheaf S X) (.up ℤ) (.up ℤ))
    [hB : B.HasTotal (.up ℤ)] [hM : (restrictMappedBicomplex X f B).HasTotal (.up ℤ)] (i j n : ℤ)
    (hn : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j) = n) :
    (restrict X f).map (B.ιTotal (.up ℤ) i j n hn) ≫
      (restrictTotalDegreeIso X f B n).hom =
    (restrictMappedBicomplex X f B).ιTotal (.up ℤ) i j n hn := by
  letI : HasColimit (restrictTotalDiagonal X B n) := hB n
  letI : HasColimit (restrictMappedTotalDiagonal X f B n) := hM n
  letI : HasColimit (restrictTotalDiagonal X B n ⋙ restrict X f) :=
    hasColimit_of_iso (restrictTotalDiagonalIso X f B n)
  change (restrict X f).map
      (colimit.ι (restrictTotalDiagonal X B n) (Discrete.mk ⟨(i,j),hn⟩)) ≫
        ((preservesColimitIso (restrict X f) _).hom ≫
          (HasColimit.isoOfNatIso (restrictTotalDiagonalIso X f B n)).hom) = _
  rw [← Category.assoc, ι_preservesColimitIso_hom, HasColimit.isoOfNatIso_ι_hom]
  simp only [restrictTotalDiagonalIso, Discrete.natIso]
  rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients




