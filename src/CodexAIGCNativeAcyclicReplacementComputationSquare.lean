import CodexAIGCNativeAcyclicHypercohomologyComputation
import CodexAIGCNativeReplacementComparisonIdentity

/-! Actual: B.18 computation is compatible with every actual
K-injective quasi-isomorphic replacement, via a derived genuine homotopy
triangle rather than an imposed comparison square. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
local instance : HasDerivedCategory (ModuleSheaf R X) :=
  HasDerivedCategory.standard (ModuleSheaf R X)

lemma nativeReplacementHomotopyIso_augmentation_triangle
    (K : CochainComplex.Plus (ModuleSheaf R X))
    (J : CochainComplex (ModuleSheaf R X) ℤ) [J.IsKInjective]
    (a : K.obj ⟶ J) [QuasiIso a] :
    nativePlusReplacementHomotopyArrow R X K ≫
        (nativeReplacementHomotopyIso R X K J a).hom =
      (HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map a := by
  apply (CochainComplex.IsKInjective.Qh_map_bijective _ J).injective
  rw [Functor.map_comp, nativePlusReplacementHomotopyArrow_Qh,
    nativeReplacementHomotopyIso_Qh_hom, nativeQuotientDerivedMap_formula]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

lemma nativeAcyclicHypercohomologyComputedIso_anyReplacement
    (K : CochainComplex.Plus (ModuleSheaf R X))
    (hK : ∀ i, NativeGlobalSectionsAcyclic R X (K.obj.X i))
    (J : CochainComplex (ModuleSheaf R X) ℤ) [J.IsKInjective]
    (a : K.obj ⟶ J) [QuasiIso a] (n : ℤ) :
    (nativeAcyclicHypercohomologyComputedIso R X K hK n).hom ≫
        homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map a) n =
      (nativeHypercohomologyAnyReplacementIso R X K J a n).hom := by
  let Γ := nativeGlobalSections R X
  let HS := HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)
  let HM := HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n
  let G := Γ.mapHomologicalComplex (.up ℤ)
  let c := (nativeReplacementHomotopyIso R X K J a).hom
  obtain ⟨t, ht⟩ := HS.map_surjective c
  have triangle : Homotopy
      (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K) ≫ t) a := by
    apply HomotopyCategory.homotopyOfEq
    rw [Functor.map_comp, ht]
    exact nativeReplacementHomotopyIso_augmentation_triangle R X K J a
  have hh := (Γ.mapHomotopy triangle).homologyMap_eq n
  simp only [Functor.map_comp, homologyMap_comp] at hh
  have hc : (nativeHypercohomologyAnyReplacementIso R X K J a n).hom =
      (nativeHypercohomologyComputedIso R X K n).hom ≫ homologyMap (G.map t) n := by
    have hn := (Γ.mapHomotopyCategoryFactors (.up ℤ)).hom.naturality t
    simp only [Functor.comp_map] at hn
    rw [ht] at hn
    have hnh := congrArg H.map hn
    simp only [Functor.map_comp] at hnh
    have hf := (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R)
      (.up ℤ) n).hom.naturality (G.map t)
    simp only [Functor.comp_map] at hf
    have p₁ := congrArg (fun z =>
      H.map ((nativeComplexDerivedGlobalSectionsFactors R X).hom.app K) ≫ z ≫
        (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) n).hom.app
          (G.obj J)) hnh
    have p₂ := congrArg (fun z =>
      H.map ((nativeComplexDerivedGlobalSectionsFactors R X).hom.app K) ≫
        H.map ((Γ.mapHomotopyCategoryFactors (.up ℤ)).hom.app
          (nativePlusInjectiveComplex R X K)) ≫ z) hf
    simp only [Category.assoc] at p₁ p₂
    convert p₁.trans p₂ using 1
    all_goals try simp only [nativeHypercohomologyAnyReplacementIso,
      nativeHypercohomologyComputedIso, nativeComplexDerivedGlobalSectionsAnyReplacementIso,
      nativeComplexDerivedGlobalSectionsComputedIso, Iso.trans_hom, Functor.mapIso_hom,
      Functor.map_comp, Category.assoc]
    all_goals rfl
  rw [hc]
  let u := G.map (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K))
  letI : QuasiIso u := nativeGlobalSectionsReplacementArrow_quasiIso R X K hK
  have hc₀ : (nativeAcyclicHypercohomologyComputedIso R X K hK n).hom ≫
      homologyMap u n = (nativeHypercohomologyComputedIso R X K n).hom := by
    change (nativeHypercohomologyComputedIso R X K n).hom ≫
      (asIso (homologyMap u n)).inv ≫ homologyMap u n = _
    simp
  rw [← hh, ← Category.assoc, hc₀]

end CodexAIGC.MixedHodge.NativeModuleSheaves


