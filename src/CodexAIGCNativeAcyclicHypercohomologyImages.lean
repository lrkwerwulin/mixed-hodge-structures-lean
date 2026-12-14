import CodexAIGCNativeAcyclicHypercohomologyNaturality

/-! Prepared, unverified: actual B.18 naturality transports images of
arbitrary actual chain maps, with genuine term Γ-acyclicity hypotheses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeAcyclicHypercohomology_range_map
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L)
    (hK : ∀ i, NativeGlobalSectionsAcyclic R X (K.obj.X i))
    (hL : ∀ i, NativeGlobalSectionsAcyclic R X (L.obj.X i)) (n : ℤ) :
    (LinearMap.range ((nativeHypercohomologyFunctor R X n).map
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map f)).hom).map
        (nativeAcyclicHypercohomologyComputedIso R X L hL n).hom.hom =
      LinearMap.range (homologyMap
        (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map f.hom) n).hom := by
  let a := (nativeHypercohomologyFunctor R X n).map
    ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map f)
  let b := homologyMap
    (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map f.hom) n
  let eK := nativeAcyclicHypercohomologyComputedIso R X K hK n
  let eL := nativeAcyclicHypercohomologyComputedIso R X L hL n
  have h : a ≫ eL.hom = eK.hom ≫ b :=
    nativeAcyclicHypercohomologyComputedIso_naturality R X f hK hL n
  ext y
  constructor
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
    refine ⟨eK.hom.hom x, ?_⟩
    exact (congrArg (fun t => t.hom x) h).symm
  · rintro ⟨x, rfl⟩
    refine ⟨a.hom (eK.inv.hom x), ⟨eK.inv.hom x, rfl⟩, ?_⟩
    have hh := congrArg (fun t => t.hom (eK.inv.hom x)) h
    simpa using hh

end CodexAIGC.MixedHodge.NativeModuleSheaves
