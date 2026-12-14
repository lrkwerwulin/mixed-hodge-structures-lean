import CodexAIGCNativeAcyclicTermQuasiIsomorphisms

/-! Prepared, unverified: actual hypercohomology of a bounded-below complex
of Γ-acyclic terms is computed by its raw sections complex, preserving the
original coefficient module and without finite-term assumptions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeGlobalSectionsReplacementArrow_quasiIso
    (K : CochainComplex.Plus (ModuleSheaf R X))
    (hK : ∀ i, NativeGlobalSectionsAcyclic R X (K.obj.X i)) :
    QuasiIso (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K))) := by
  let I : CochainComplex.Plus (ModuleSheaf R X) :=
    ⟨nativePlusInjectiveComplex R X K, ⟨nativePlusLowerBound R X K - 1, inferInstance⟩⟩
  let a : K ⟶ I := ObjectProperty.homMk
    (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K))
  letI : QuasiIso a.hom := by
    change QuasiIso (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K))
    infer_instance
  apply nativeGlobalSections_map_quasiIso_of_acyclic_terms R X a hK
  intro i n
  exact nativeHigherGlobalSections_injective R X _ n

def nativeAcyclicHypercohomologyComputedIso
    (K : CochainComplex.Plus (ModuleSheaf R X))
    (hK : ∀ i, NativeGlobalSectionsAcyclic R X (K.obj.X i)) (n : ℤ) :
    (nativeHypercohomologyFunctor R X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj K) ≅
    (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj K.obj).homology n := by
  let g := ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
    (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K))
  letI : QuasiIso g := nativeGlobalSectionsReplacementArrow_quasiIso R X K hK
  exact nativeHypercohomologyComputedIso R X K n ≪≫
    (asIso (HomologicalComplex.homologyMap g n)).symm

end CodexAIGC.MixedHodge.NativeModuleSheaves
