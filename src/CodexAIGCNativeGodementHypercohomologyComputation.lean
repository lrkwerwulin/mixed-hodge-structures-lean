import CodexAIGCNativeCanonicalGodementAugmentationQuasiIso

/-! Prepared, unverified: actual hypercohomology of the original bounded
complex is computed by sections of its genuine total Godement resolution.
The augmentation QI is derived upstream, never assumed as a user condition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeGodementHypercohomologyComputedIso
    (K : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    (nativeHypercohomologyFunctor R X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj K) ≅
      (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj
        ((nativeBoundedGodementTotalFunctor R X).obj K).obj).homology n :=
  by
    let W := CochainComplex.Plus.quasiIso (ModuleSheaf R X)
    let a := (nativeBoundedGodementTotalAugmentation R X).app K
    letI : IsIso (W.Q.map a) := Localization.inverts W.Q W a
      (show QuasiIso a.hom from inferInstance)
    exact (nativeHypercohomologyFunctor R X n).mapIso (asIso (W.Q.map a)) ≪≫
      nativeBoundedGodementSectionsComputedIso R X K n
lemma nativeGodementHypercohomologyComputedIso_naturality
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) (n : ℤ) :
    (nativeHypercohomologyFunctor R X n).map
        ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map f) ≫
        (nativeGodementHypercohomologyComputedIso R X L n).hom =
      (nativeGodementHypercohomologyComputedIso R X K n).hom ≫
        homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
          ((nativeBoundedGodementTotalFunctor R X).map f).hom) n := by
  let P := (CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q ⋙
    nativeHypercohomologyFunctor R X n
  have ha : P.map f ≫ P.map ((nativeBoundedGodementTotalAugmentation R X).app L) =
      P.map ((nativeBoundedGodementTotalAugmentation R X).app K) ≫
        P.map ((nativeBoundedGodementTotalFunctor R X).map f) := by
    have h := (nativeBoundedGodementTotalAugmentation R X).naturality f
    change f ≫ (nativeBoundedGodementTotalAugmentation R X).app L =
      (nativeBoundedGodementTotalAugmentation R X).app K ≫
        (nativeBoundedGodementTotalFunctor R X).map f at h
    simpa only [Functor.map_comp] using congrArg P.map h
  have he := nativeBoundedGodementSectionsComputedIso_naturality R X f n
  change P.map ((nativeBoundedGodementTotalFunctor R X).map f) ≫
      (nativeBoundedGodementSectionsComputedIso R X L n).hom =
    (nativeBoundedGodementSectionsComputedIso R X K n).hom ≫
      homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
        ((nativeBoundedGodementTotalFunctor R X).map f).hom) n at he
  change P.map f ≫
      (P.map ((nativeBoundedGodementTotalAugmentation R X).app L) ≫
        (nativeBoundedGodementSectionsComputedIso R X L n).hom) =
    (P.map ((nativeBoundedGodementTotalAugmentation R X).app K) ≫
      (nativeBoundedGodementSectionsComputedIso R X K n).hom) ≫ _
  rw [← Category.assoc, ha, Category.assoc, he, Category.assoc]

end CodexAIGC.MixedHodge.NativeModuleSheaves
