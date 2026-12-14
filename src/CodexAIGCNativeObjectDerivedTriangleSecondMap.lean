import CodexAIGCNativeDerivedConeInclusionNaturality
import CodexAIGCNativeObjectDerivedTriangleFirstMap

/-! Prepared, unverified: the second triangle map is identified with the
actual object R^nΓ map of the quotient in the source short exact sequence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeObjectSESConeInrProjection
    (S : ShortComplex (ModuleSheaf R X)) :
    nativeBoundedMappingConeInr R X (nativeObjectSESFirstMap R X S) ≫
      nativeObjectSESConeProjection R X S = nativeSheafObjectAsBoundedComplexMap R X S.g := by
  apply ObjectProperty.hom_ext
  exact CochainComplex.mappingCone.inr_descShortComplex (nativeSheafObjectShortComplex R X S)

lemma nativeObjectDerivedTriangleSecondMap_square
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact) (n : ℕ) :
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) (n : ℤ)).map
      (nativeGlobalSectionsReplacementTriangle R X (nativeObjectSESFirstMap R X S)).mor₂ ≫
      (nativeObjectDerivedTriangleThirdIso R X S hS n).hom =
    (nativeObjectDerivedTriangleSecondIso R X S n).hom ≫
      (nativeDerivedGlobalSections R X n).map S.g := by
  let f := nativeObjectSESFirstMap R X S
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) (n : ℤ)
  let P := (CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q ⋙
    nativeHypercohomologyFunctor R X (n : ℤ)
  let σ := H.mapIso ((nativeComplexDerivedGlobalSectionsFactors R X).app
    (nativeSheafObjectAsBoundedComplex R X S.X₂))
  let c := H.mapIso (nativeDerivedReplacementConeIso R X f)
  let a := P.map (nativeObjectSESConeProjection R X S)
  let b := H.map (nativeGlobalSectionsReplacementTriangle R X f).mor₂
  have hc : P.map (nativeBoundedMappingConeInr R X f) ≫ c.hom = σ.hom ≫ b := by
    convert congrArg H.map (nativeDerivedReplacementConeInr_square R X f) using 1
    all_goals try simp only [Functor.map_comp]
    all_goals rfl
  have hp : P.map (nativeBoundedMappingConeInr R X f) ≫ a =
      P.map (nativeSheafObjectAsBoundedComplexMap R X S.g) := by
    rw [← P.map_comp, nativeObjectSESConeInrProjection]
  have hn := nativeObjectComplexDerivedGlobalSectionsIso_naturality R X S.g n
  apply (cancel_epi σ.hom).mp
  change σ.hom ≫ b ≫ (c.inv ≫ a ≫
      (nativeObjectComplexDerivedGlobalSectionsIso R X S.X₃ n).hom) =
    σ.hom ≫ (σ.inv ≫ (nativeObjectComplexDerivedGlobalSectionsIso R X S.X₂ n).hom) ≫ _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc σ.hom b, ← hc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (P.map (nativeBoundedMappingConeInr R X f)) a, hp]
  exact hn

end CodexAIGC.MixedHodge.NativeModuleSheaves
