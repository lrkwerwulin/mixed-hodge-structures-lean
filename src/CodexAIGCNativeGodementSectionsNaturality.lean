import CodexAIGCNativeGodementSectionsComputation
import CodexAIGCNativeGodementObjectNaturality
import CodexAIGCNativeComplexFunctorExtendNaturality

/-! Prepared, unverified: the actual Nat-indexed Godement sections
computation is natural, including the extension and homology dictionaries. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeGodementSectionsComputedIso_naturality
    {A B : ModuleSheaf R X} (f : A ⟶ B) (n : ℕ) :
    (nativeDerivedGlobalSections R X n).map f ≫
        (nativeGodementSectionsComputedIso R X B n).hom =
      (nativeGodementSectionsComputedIso R X A n).hom ≫
        homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℕ)).map
          ((NativeGodement.resolutionFunctor R X).map f)) n := by
  let G := nativeGlobalSections R X
  let E := (NativeGodement.resolutionFunctor R X).obj A
  let D := (NativeGodement.resolutionFunctor R X).obj B
  let φ := (NativeGodement.resolutionFunctor R X).map f
  let H := homologyFunctor (ModuleCat R) (.up ℤ) (n : ℤ)
  have hc := nativeGodementObjectComputedIso_naturality R X f n
  have he := congrArg H.map
    (nativeFunctorMapComplexExtendIso_naturality G ComplexShape.embeddingUpNat φ)
  have hh := extendHomologyIso_hom_naturality
    ((G.mapHomologicalComplex (.up ℕ)).map φ) ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl)
  dsimp only [nativeGodementSectionsComputedIso, Iso.trans_hom]
  simp only [Category.assoc]
  rw [← Category.assoc, hc]
  simp only [Category.assoc]
  have he' : homologyMap ((G.mapHomologicalComplex (.up ℤ)).map
      (extendMap φ ComplexShape.embeddingUpNat)) (n : ℤ) ≫
      H.map (nativeFunctorMapComplexExtendIso G D ComplexShape.embeddingUpNat).hom =
    H.map (nativeFunctorMapComplexExtendIso G E ComplexShape.embeddingUpNat).hom ≫
      homologyMap (extendMap ((G.mapHomologicalComplex (.up ℕ)).map φ)
        ComplexShape.embeddingUpNat) (n : ℤ) := by
    simp only [Functor.map_comp] at he
    change homologyMap ((G.mapHomologicalComplex (.up ℤ)).map
        (extendMap φ ComplexShape.embeddingUpNat)) (n : ℤ) ≫
        H.map (nativeFunctorMapComplexExtendIso G D ComplexShape.embeddingUpNat).hom =
      H.map (nativeFunctorMapComplexExtendIso G E ComplexShape.embeddingUpNat).hom ≫
        homologyMap (extendMap ((G.mapHomologicalComplex (.up ℕ)).map φ)
          ComplexShape.embeddingUpNat) (n : ℤ) at he
    exact he
  change (nativeGodementObjectComputedIso R X A n).hom ≫
      (homologyMap ((G.mapHomologicalComplex (.up ℤ)).map
        (extendMap φ ComplexShape.embeddingUpNat)) (n : ℤ) ≫
        H.map (nativeFunctorMapComplexExtendIso G D ComplexShape.embeddingUpNat).hom ≫
          (((G.mapHomologicalComplex (.up ℕ)).obj D).extendHomologyIso
            ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f n=(n:ℤ) from rfl)).hom) =
    (nativeGodementObjectComputedIso R X A n).hom ≫
      (H.map (nativeFunctorMapComplexExtendIso G E ComplexShape.embeddingUpNat).hom ≫
        (((G.mapHomologicalComplex (.up ℕ)).obj E).extendHomologyIso
          ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f n=(n:ℤ) from rfl)).hom ≫
            homologyMap ((G.mapHomologicalComplex (.up ℕ)).map φ) n)
  apply congrArg (fun t => (nativeGodementObjectComputedIso R X A n).hom ≫ t)
  rw [← Category.assoc, he', Category.assoc, hh]

end CodexAIGC.MixedHodge.NativeModuleSheaves
