import CodexAIGCNativeGodementResolutionExactFunctor
import CodexAIGCNativeGodementAugmentationNaturality
import Mathlib.Algebra.Homology.HomologicalBicomplex

/-! Prepared and unverified: applying the actual functorial Godement
resolution to a sheaf complex gives an actual bicomplex. Its horizontal and
vertical differentials commute by functoriality; its augmentation consists
of the genuine quasi-isomorphisms of the individual sheaf resolutions.
This file does not claim a quasi-isomorphism of total complexes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def bicomplexFunctor : CochainComplex (SheafCategory R X) ℤ ⥤
    HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℕ) :=
  (resolutionFunctor R X).mapHomologicalComplex (.up ℤ)

def singleColumnFunctor : CochainComplex (SheafCategory R X) ℤ ⥤
    HomologicalComplex₂ (SheafCategory R X) (.up ℤ) (.up ℕ) :=
  (CochainComplex.single₀ (SheafCategory R X)).mapHomologicalComplex (.up ℤ)

def bicomplexAugmentation : singleColumnFunctor R X ⟶ bicomplexFunctor R X :=
  NatTrans.mapHomologicalComplex (resolutionAugmentationNat R X) (.up ℤ)

@[simp] lemma bicomplexFunctor_term (K : CochainComplex (SheafCategory R X) ℤ)
    (i : ℤ) (j : ℕ) :
    (((bicomplexFunctor R X).obj K).X i).X j = (degreeFunctor R X j).obj (K.X i) := rfl

@[simp] lemma bicomplexAugmentation_column (K : CochainComplex (SheafCategory R X) ℤ)
    (i : ℤ) :
    ((bicomplexAugmentation R X).app K).f i = resolutionAugmentation R X (K.X i) := rfl

instance bicomplexAugmentation_column_quasiIso
    (K : CochainComplex (SheafCategory R X) ℤ) (i : ℤ) :
    QuasiIso (((bicomplexAugmentation R X).app K).f i) :=
  resolutionAugmentation_quasiIso R X (K.X i)

theorem bicomplexFunctor_column_exactAt
    (K : CochainComplex (SheafCategory R X) ℤ) (i : ℤ) (j : ℕ) (hj : 0 < j) :
    (((bicomplexFunctor R X).obj K).X i).ExactAt j := by
  cases j with
  | zero => omega
  | succ n => exact resolution_positive_exact R X (K.X i) n

theorem bicomplexFunctor_commuting_differentials
    (K : CochainComplex (SheafCategory R X) ℤ) (i i' : ℤ) (j j' : ℕ) :
    (((bicomplexFunctor R X).obj K).d i i').f j ≫
      (((bicomplexFunctor R X).obj K).X i').d j j' =
    (((bicomplexFunctor R X).obj K).X i).d j j' ≫
      (((bicomplexFunctor R X).obj K).d i i').f j' :=
  HomologicalComplex₂.d_comm _ i i' j j'

end CodexAIGC.MixedHodge.NativeGodement
