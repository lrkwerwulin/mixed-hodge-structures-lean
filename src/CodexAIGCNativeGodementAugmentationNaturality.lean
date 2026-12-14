import CodexAIGCNativeGodementResolutionExactness

/-! Actual: the actual Godement augmentation is a natural
transformation from the genuine degree-zero complex functor to the
genuine resolution functor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma resolutionAugmentation_f_zero (A : SheafCategory R X) :
    (resolutionAugmentation R X A).f 0 = (augmentation R X).app A :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

def resolutionAugmentationNat :
    CochainComplex.single₀ (SheafCategory R X) ⟶ resolutionFunctor R X where
  app := resolutionAugmentation R X
  naturality A B f := by
    apply HomologicalComplex.Hom.ext
    funext n
    cases n with
    | zero =>
      simp only [comp_f,CochainComplex.single₀_map_f_zero,resolutionAugmentation_f_zero]
      exact (augmentation R X).naturality f
    | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 A (n+1)
        (by omega)).eq_of_src _ _

instance resolutionAugmentationNat_app_quasiIso (A : SheafCategory R X) :
    QuasiIso ((resolutionAugmentationNat R X).app A) :=
  resolutionAugmentation_quasiIso R X A

end CodexAIGC.MixedHodge.NativeGodement

