import CodexAIGCNativeGodementTotalTermAcyclicity
import CodexAIGCNativeGodementTotalLowerBound
import CodexAIGCNativeAcyclicHypercohomologyNaturality

/-! Prepared, unverified: the genuine bounded-below total Godement
functor has Γ-acyclic terms, so B.18 computes its hypercohomology by actual
sections. Identification with the original complex still requires the
separate actual total augmentation QI. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeBoundedGodementTotalFunctor :
    CochainComplex.Plus (ModuleSheaf R X) ⥤ CochainComplex.Plus (ModuleSheaf R X) where
  obj K := ⟨(NativeGodement.totalResolutionFunctor R X).obj K.obj, by
    obtain ⟨d,hd⟩ := K.property
    letI := hd
    exact ⟨d, NativeGodement.totalResolution_isStrictlyGE R X K.obj d⟩⟩
  map f := ObjectProperty.homMk ((NativeGodement.totalResolutionFunctor R X).map f.hom)
  map_id K := by
    apply ObjectProperty.hom_ext
    exact (NativeGodement.totalResolutionFunctor R X).map_id K.obj
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact (NativeGodement.totalResolutionFunctor R X).map_comp f.hom g.hom

lemma nativeBoundedGodementTotalTerm_acyclic
    (K : CochainComplex.Plus (ModuleSheaf R X)) (i : ℤ) :
    NativeGlobalSectionsAcyclic R X
      (((nativeBoundedGodementTotalFunctor R X).obj K).obj.X i) := by
  obtain ⟨d,hd⟩ := K.property
  letI := hd
  exact nativeGodementTotalTerm_acyclic R X K.obj d i

def nativeBoundedGodementSectionsComputedIso
    (K : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    (nativeHypercohomologyFunctor R X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj
        ((nativeBoundedGodementTotalFunctor R X).obj K)) ≅
      (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj
        ((nativeBoundedGodementTotalFunctor R X).obj K).obj).homology n :=
  nativeAcyclicHypercohomologyComputedIso R X _
    (nativeBoundedGodementTotalTerm_acyclic R X K) n

lemma nativeBoundedGodementSectionsComputedIso_naturality
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) (n : ℤ) :
    (nativeHypercohomologyFunctor R X n).map
        ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map
          ((nativeBoundedGodementTotalFunctor R X).map f)) ≫
        (nativeBoundedGodementSectionsComputedIso R X L n).hom =
      (nativeBoundedGodementSectionsComputedIso R X K n).hom ≫
        homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
          ((nativeBoundedGodementTotalFunctor R X).map f).hom) n :=
  nativeAcyclicHypercohomologyComputedIso_naturality R X
    ((nativeBoundedGodementTotalFunctor R X).map f)
    (nativeBoundedGodementTotalTerm_acyclic R X K)
    (nativeBoundedGodementTotalTerm_acyclic R X L) n

end CodexAIGC.MixedHodge.NativeModuleSheaves
