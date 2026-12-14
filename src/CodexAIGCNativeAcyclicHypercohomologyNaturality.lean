import CodexAIGCNativeAcyclicHypercohomologyComputation
import CodexAIGCNativeHypercohomologyComputedMapNaturality

/-! Prepared, unverified: the B.18 computation is natural for the actual
source chain map. Its arrow square is derived from the genuine replacement
homotopy, without a compatibility hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeAcyclicHypercohomologyComputedIso_naturality
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L)
    (hK : ∀ i, NativeGlobalSectionsAcyclic R X (K.obj.X i))
    (hL : ∀ i, NativeGlobalSectionsAcyclic R X (L.obj.X i)) (n : ℤ) :
    (nativeHypercohomologyFunctor R X n).map
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map f) ≫
        (nativeAcyclicHypercohomologyComputedIso R X L hL n).hom =
    (nativeAcyclicHypercohomologyComputedIso R X K hK n).hom ≫
      HomologicalComplex.homologyMap
        (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map f.hom) n := by
  let G := (nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)
  let uK := G.map (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K))
  let uL := G.map (nativeComplexInjectiveReplacementι R X L.obj (nativePlusLowerBound R X L))
  let aK := HomologicalComplex.homologyMap uK n
  let aL := HomologicalComplex.homologyMap uL n
  letI : QuasiIso uK := nativeGlobalSectionsReplacementArrow_quasiIso R X K hK
  letI : QuasiIso uL := nativeGlobalSectionsReplacementArrow_quasiIso R X L hL
  letI : IsIso aL := inferInstance
  have hk : (nativeAcyclicHypercohomologyComputedIso R X K hK n).hom ≫ aK =
      (nativeHypercohomologyComputedIso R X K n).hom := by
    simp [nativeAcyclicHypercohomologyComputedIso, aK, uK, G, Category.assoc]
  have hl : (nativeAcyclicHypercohomologyComputedIso R X L hL n).hom ≫ aL =
      (nativeHypercohomologyComputedIso R X L n).hom := by
    simp [nativeAcyclicHypercohomologyComputedIso, aL, uL, G, Category.assoc]
  have hs : HomologicalComplex.homologyMap (G.map f.hom) n ≫ aL =
      aK ≫ HomologicalComplex.homologyMap (G.map (nativeReplacementChainMap R X f)) n := by
    have h := ((nativeGlobalSections R X).mapHomotopy
      (nativeReplacementChainMap_homotopy R X f)).homologyMap_eq n
    simpa only [Functor.map_comp, HomologicalComplex.homologyMap_comp] using h
  apply (cancel_mono aL).mp
  simp only [Category.assoc]
  rw [hl, hs, ← Category.assoc, hk]
  exact nativeHypercohomologyComputedIso_naturality R X f n

end CodexAIGC.MixedHodge.NativeModuleSheaves
