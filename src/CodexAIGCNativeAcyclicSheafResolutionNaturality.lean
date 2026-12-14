import CodexAIGCNativeAcyclicSheafResolutionComputation
import CodexAIGCNativeAcyclicHypercohomologyNaturality
import CodexAIGCNativeObjectDerivedGlobalSectionsNaturality

/-! Prepared, unverified: B.18 computation respects the genuine augmented
resolution square. No derived or cohomology compatibility is added as input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeAcyclicSheafResolutionComputedIso_naturality
    {S T : ModuleSheaf R X} (f : S ⟶ T)
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (g : K ⟶ L)
    (a : nativeSheafObjectAsBoundedComplex R X S ⟶ K) [QuasiIso a.hom]
    (b : nativeSheafObjectAsBoundedComplex R X T ⟶ L) [QuasiIso b.hom]
    (hK : ∀ i, NativeGlobalSectionsAcyclic R X (K.obj.X i))
    (hL : ∀ i, NativeGlobalSectionsAcyclic R X (L.obj.X i))
    (square : nativeSheafObjectAsBoundedComplexMap R X f ≫ b = a ≫ g) (n : ℕ) :
    (nativeDerivedGlobalSections R X n).map f ≫
      (nativeAcyclicSheafResolutionComputedIso R X T L b hL n).hom =
    (nativeAcyclicSheafResolutionComputedIso R X S K a hK n).hom ≫
      HomologicalComplex.homologyMap
        (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map g.hom) (n : ℤ) := by
  let P := (CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q ⋙
    nativeHypercohomologyFunctor R X (n : ℤ)
  let eS := nativeObjectComplexDerivedGlobalSectionsIso R X S n
  let eT := nativeObjectComplexDerivedGlobalSectionsIso R X T n
  have hi : (nativeDerivedGlobalSections R X n).map f ≫ eT.inv =
      eS.inv ≫ P.map (nativeSheafObjectAsBoundedComplexMap R X f) := by
    have h := nativeObjectComplexDerivedGlobalSectionsIso_naturality R X f n
    change P.map (nativeSheafObjectAsBoundedComplexMap R X f) ≫ eT.hom =
      eS.hom ≫ (nativeDerivedGlobalSections R X n).map f at h
    have hh := congrArg (fun t => eS.inv ≫ t ≫ eT.inv) h
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp] using hh.symm
  have hs : P.map (nativeSheafObjectAsBoundedComplexMap R X f) ≫ P.map b =
      P.map a ≫ P.map g := by
    rw [← P.map_comp, square, P.map_comp]
  have hn := nativeAcyclicHypercohomologyComputedIso_naturality R X g hK hL (n : ℤ)
  change (nativeDerivedGlobalSections R X n).map f ≫
      (eT.inv ≫ P.map b ≫ (nativeAcyclicHypercohomologyComputedIso R X L hL (n : ℤ)).hom) =
    (eS.inv ≫ P.map a ≫ (nativeAcyclicHypercohomologyComputedIso R X K hK (n : ℤ)).hom) ≫ _
  rw [← Category.assoc, hi]
  simp only [Category.assoc]
  rw [← Category.assoc (P.map (nativeSheafObjectAsBoundedComplexMap R X f)) (P.map b), hs]
  simp only [Category.assoc]
  change P.map g ≫ (nativeAcyclicHypercohomologyComputedIso R X L hL (n : ℤ)).hom =
    (nativeAcyclicHypercohomologyComputedIso R X K hK (n : ℤ)).hom ≫
      HomologicalComplex.homologyMap
        (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map g.hom) (n : ℤ) at hn
  exact congrArg (fun t => eS.inv ≫ P.map a ≫ t) hn

end CodexAIGC.MixedHodge.NativeModuleSheaves
