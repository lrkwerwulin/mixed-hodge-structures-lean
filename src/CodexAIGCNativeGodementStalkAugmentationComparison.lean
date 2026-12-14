import CodexAIGCNativeGodementStalkExtendComparison
import CodexAIGCNativeGodementIntegerTotal

/-! Actual: genuine single-complex/stalk comparison and the
actual augmentation square, followed by its integer zero-extension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
open NativeModuleSheaves
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def natSingleStalkIso (x : X) :
    CochainComplex.single₀ (SheafCategory R X) ⋙
      (godementStalkFunctor R X x).mapHomologicalComplex (.up ℕ) ≅
    stalkSingleFunctor R X x :=
  HomologicalComplex.singleMapHomologicalComplex
    (godementStalkFunctor R X x) (.up ℕ) 0

lemma natAugmentation_stalk_square (x : X) (A : SheafCategory R X) :
    ((godementStalkFunctor R X x).mapHomologicalComplex (.up ℕ)).map
        (resolutionAugmentation R X A) =
      (natSingleStalkIso R X x).hom.app A ≫
        stalkResolutionAugmentation R X x A := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
      simp only [Functor.mapHomologicalComplex_map_f, comp_f,
        resolutionAugmentation_f_zero, stalkResolutionAugmentation_f_zero,
        natSingleStalkIso, HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
      simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
  | succ n =>
      exact ((godementStalkFunctor R X x).map_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 A (n+1)
          (by omega))).eq_of_src _ _

def extendedSingleStalkIso (x : X) (A : SheafCategory R X) :
    ((godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)).obj
        ((integerSingleFunctor R X).obj A) ≅ integerStalkSingleComplex R X x A :=
  nativeFunctorMapComplexExtendIso (godementStalkFunctor R X x)
      ((CochainComplex.single₀ (SheafCategory R X)).obj A)
      ComplexShape.embeddingUpNat ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R)).mapIso
      ((natSingleStalkIso R X x).app A)

def extendedSingleStalkFunctor (x : X) :
    SheafCategory R X ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  integerSingleFunctor R X ⋙
    (godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)

instance extendedSingleStalkFunctor_additive (x : X) :
    (extendedSingleStalkFunctor R X x).Additive := by
  unfold extendedSingleStalkFunctor
  infer_instance

def extendedSingleStalkNatIso (x : X) :
    extendedSingleStalkFunctor R X x ≅ integerStalkSingleFunctor R X x := by
  let e : extendedSingleStalkFunctor R X x ≅
      (CochainComplex.single₀ (SheafCategory R X) ⋙
        (godementStalkFunctor R X x).mapHomologicalComplex (.up ℕ)) ⋙
          ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R) :=
    NatIso.ofComponents
    (fun A => nativeFunctorMapComplexExtendIso (godementStalkFunctor R X x)
      ((CochainComplex.single₀ (SheafCategory R X)).obj A)
      ComplexShape.embeddingUpNat)
    (fun f => nativeFunctorMapComplexExtendIso_naturality
      (godementStalkFunctor R X x) ComplexShape.embeddingUpNat
      ((CochainComplex.single₀ (SheafCategory R X)).map f))
  exact e ≪≫
    Functor.isoWhiskerRight (natSingleStalkIso R X x)
      (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R))

lemma integerAugmentation_stalk_square (x : X) (A : SheafCategory R X) :
    ((godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)).map
        ((integerResolutionAugmentation R X).app A) ≫
      (extendedResolutionStalkIso R X x).hom.app A =
    (extendedSingleStalkIso R X x A).hom ≫
      integerStalkResolutionAugmentation R X x A := by
  have h := nativeFunctorMapComplexExtendIso_naturality
    (godementStalkFunctor R X x) ComplexShape.embeddingUpNat
    (resolutionAugmentation R X A)
  have hα := congrArg
    ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R)).map)
    (natAugmentation_stalk_square R X x A)
  simp only [Functor.map_comp] at hα
  have h' := congrArg
    (fun f => (nativeFunctorMapComplexExtendIso (godementStalkFunctor R X x)
      ((CochainComplex.single₀ (SheafCategory R X)).obj A)
      ComplexShape.embeddingUpNat).hom ≫ f) hα
  exact h.trans (h'.trans (Category.assoc _ _ _).symm)

end CodexAIGC.MixedHodge.NativeGodement




