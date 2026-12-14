import CodexAIGCNativeGodementHypercohomologyComputation

/-! Prepared, unverified: actual Godement computation transports images of
arbitrary actual chain maps, without term acyclicity assumptions on the original complexes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeGodementHypercohomology_range_map
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L)
    (n : ℤ) :
    (LinearMap.range ((nativeHypercohomologyFunctor R X n).map
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map f)).hom).map
        (nativeGodementHypercohomologyComputedIso R X L n).hom.hom =
      LinearMap.range (homologyMap
        (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map ((nativeBoundedGodementTotalFunctor R X).map f).hom) n).hom := by
  let a := (nativeHypercohomologyFunctor R X n).map
    ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map f)
  let b := homologyMap
    (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map ((nativeBoundedGodementTotalFunctor R X).map f).hom) n
  let eK := nativeGodementHypercohomologyComputedIso R X K n
  let eL := nativeGodementHypercohomologyComputedIso R X L n
  have h : a ≫ eL.hom = eK.hom ≫ b :=
    nativeGodementHypercohomologyComputedIso_naturality R X f n
  ext y
  constructor
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
    refine ⟨eK.hom.hom x, ?_⟩
    exact (congrArg (fun t => t.hom x) h).symm
  · rintro ⟨x, rfl⟩
    refine ⟨a.hom (eK.inv.hom x), ⟨eK.inv.hom x, rfl⟩, ?_⟩
    have hh := congrArg (fun t => t.hom (eK.inv.hom x)) h
    change eL.hom.hom (a.hom (eK.inv.hom x)) =
      b.hom (eK.hom.hom (eK.inv.hom x)) at hh
    have hx := congrArg (fun t => t.hom x) eK.inv_hom_id
    change eK.hom.hom (eK.inv.hom x) = x at hx
    rw [hx] at hh
    exact hh

end CodexAIGC.MixedHodge.NativeModuleSheaves
