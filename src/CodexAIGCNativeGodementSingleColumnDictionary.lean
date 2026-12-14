import CodexAIGCNativeGodementIntegerTotal
import CodexAIGCNativeObjectShortExactComplexes

/-! Prepared, unverified: actual integer single-column coefficient
dictionaries for the total collapse construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeGodementIntegerSingleZeroNatIso :
    NativeGodement.integerSingleFunctor R X ⋙ eval (ModuleSheaf R X) (.up ℤ) 0 ≅
      𝟭 (ModuleSheaf R X) :=
  Functor.isoWhiskerRight (nativeSheafObjectComplexSingleIso R X)
      (eval (ModuleSheaf R X) (.up ℤ) 0) ≪≫
    singleCompEvalIsoSelf (ModuleSheaf R X) (.up ℤ) 0

lemma nativeGodementIntegerSingleZero_naturality
    {A B : ModuleSheaf R X} (f : A ⟶ B) :
    ((NativeGodement.integerSingleFunctor R X).map f).f 0 ≫
        (nativeGodementIntegerSingleZeroNatIso R X).hom.app B =
      (nativeGodementIntegerSingleZeroNatIso R X).hom.app A ≫ f :=
  (nativeGodementIntegerSingleZeroNatIso R X).hom.naturality f

lemma nativeGodementIntegerSingle_isZero
    (A : ModuleSheaf R X) (j : ℤ) (hj : j ≠ 0) :
    IsZero (((NativeGodement.integerSingleFunctor R X).obj A).X j) := by
  let e := (eval (ModuleSheaf R X) (.up ℤ) j).mapIso
    ((nativeSheafObjectComplexSingleIso R X).app A)
  exact (isZero_single_obj_X (.up ℤ) 0 A j hj).of_iso e

lemma nativeGodementIntegerSingle_d_zero
    (A : ModuleSheaf R X) (i j : ℤ) :
    ((NativeGodement.integerSingleFunctor R X).obj A).d i j = 0 := by
  let e := (nativeSheafObjectComplexSingleIso R X).app A
  apply (cancel_mono (e.hom.f j)).mp
  rw [zero_comp]
  change ((nativeSheafObjectComplexFunctor R X).obj A).d i j ≫ e.hom.f j = 0
  rw [← e.hom.comm, single_obj_d, comp_zero]

end CodexAIGC.MixedHodge.NativeModuleSheaves
