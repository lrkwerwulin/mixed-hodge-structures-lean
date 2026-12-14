import CodexAIGCNativeGodementStalkTotalSigns
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! Actual: degreewise comparison between the stalk of the
actual signed total and the total of the actual stalk bicomplex. The
comparison comes from preservation of coproducts by the stalk adjunction. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

instance godementStalkFunctor_preservesColimits (x : X) :
    PreservesColimits (godementStalkFunctor R X x) := by
  letI : (godementStalkFunctor R X x).IsLeftAdjoint :=
    (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x).isLeftAdjoint
  infer_instance

abbrev StalkDiagonalIndex (n : ℤ) := {ij : ℤ × ℤ // ij.1+ij.2=n}

def stalkTotalDiagonal (B : HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ))
    (n : ℤ) : Discrete (StalkDiagonalIndex n) ⥤ SheafCategory R X :=
  Discrete.functor (fun ij => (B.X ij.val.1).X ij.val.2)

def stalkMappedBicomplex (x : X)
    (B : HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ)) :
    HomologicalComplex₂ (ModuleCat.{u} R) (.up ℤ) (.up ℤ) :=
  (((godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)).mapHomologicalComplex
    (.up ℤ)).obj B

instance stalkMappedBicomplex_hasTotal (x : X)
    (B : HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ)) :
    (stalkMappedBicomplex R X x B).HasTotal (.up ℤ) := by
  intro n
  infer_instance

def stalkMappedTotalDiagonal (x : X)
    (B : HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ)) (n : ℤ) :
    Discrete (StalkDiagonalIndex n) ⥤ ModuleCat.{u} R :=
  Discrete.functor (fun ij => ((stalkMappedBicomplex R X x B).X ij.val.1).X ij.val.2)

def stalkTotalDiagonalIso (x : X)
    (B : HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ)) (n : ℤ) :
    stalkTotalDiagonal R X B n ⋙ godementStalkFunctor R X x ≅
      stalkMappedTotalDiagonal R X x B n :=
  Discrete.natIso (fun _ => Iso.refl _)

def stalkTotalDegreeIso (x : X)
    (B : HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ))
    [B.HasTotal (.up ℤ)] (n : ℤ) :
    (godementStalkFunctor R X x).obj ((B.total (.up ℤ)).X n) ≅
      ((stalkMappedBicomplex R X x B).total (.up ℤ)).X n :=
  preservesColimitIso (godementStalkFunctor R X x) (stalkTotalDiagonal R X B n) ≪≫
    HasColimit.isoOfNatIso (stalkTotalDiagonalIso R X x B n)

@[reassoc] lemma stalkTotalDegreeIso_inclusion (x : X)
    (B : HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℤ))
    [B.HasTotal (.up ℤ)] (i j n : ℤ)
    (hn : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j) = n) :
    (godementStalkFunctor R X x).map (B.ιTotal (.up ℤ) i j n hn) ≫
      (stalkTotalDegreeIso R X x B n).hom =
    (stalkMappedBicomplex R X x B).ιTotal (.up ℤ) i j n hn := by
  change (godementStalkFunctor R X x).map
      (colimit.ι (stalkTotalDiagonal R X B n) (Discrete.mk ⟨(i,j),hn⟩)) ≫
        ((preservesColimitIso (godementStalkFunctor R X x) _).hom ≫
          (HasColimit.isoOfNatIso (stalkTotalDiagonalIso R X x B n)).hom) = _
  rw [← Category.assoc, ι_preservesColimitIso_hom, HasColimit.isoOfNatIso_ι_hom]
  simp only [stalkTotalDiagonalIso, Discrete.natIso]
  rfl

end CodexAIGC.MixedHodge.NativeGodement




