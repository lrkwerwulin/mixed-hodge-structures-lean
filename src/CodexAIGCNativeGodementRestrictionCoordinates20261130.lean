import CodexAIGCNativeGodementResolutionRestrictionCompatibility20261130
import CodexAIGCNativeGodementTotalDirectImageComparison
import CodexAIGCNativeComplexFunctorExtendCoordinates
import CodexAIGCNativeRestrictionGodementAugmentationComponents

/-!
# Coordinate formulas for coefficient restriction of the Godement comparison

Candidate, not yet compiled as an independent module. These three bodies
are extracted unchanged from the prior total-comparison candidate. They
retain the actual integer extension coordinates and total coefficient
inclusion. The spatial total square is proved in the next module.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open NativeModuleSheaves NativeGodement

variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (φ : R →+* S)

/-- The original integer coefficient comparison in a natural degree,
including both of its actual extension identifications. -/
theorem restrictIntegerGodementNatIso_hom_f (A : ModuleSheaf S X) (n : ℕ) :
    ((restrictIntegerGodementNatIso X φ).hom.app A).f
        (ComplexShape.embeddingUpNat.f n) =
      (restrict X φ).map
        (((resolutionFunctor S X).obj A).extendXIso ComplexShape.embeddingUpNat (i := n)
          (show ComplexShape.embeddingUpNat.f n = ComplexShape.embeddingUpNat.f n from rfl)).hom ≫
      (restrictGodementResolutionIso X φ A).hom.f n ≫
        (((resolutionFunctor R X).obj ((restrict X φ).obj A)).extendXIso
          ComplexShape.embeddingUpNat (i := n)
            (show ComplexShape.embeddingUpNat.f n = ComplexShape.embeddingUpNat.f n from rfl)).inv := by
  change (nativeFunctorMapComplexExtendIso (restrict X φ)
      ((resolutionFunctor S X).obj A) ComplexShape.embeddingUpNat).hom.f
        (ComplexShape.embeddingUpNat.f n) ≫
      (extendMap (restrictGodementResolutionIso X φ A).hom
        ComplexShape.embeddingUpNat).f (ComplexShape.embeddingUpNat.f n) = _
  rw [extendMap_f _ _ (show
    ComplexShape.embeddingUpNat.f n = ComplexShape.embeddingUpNat.f n from rfl)]
  simpa only [Category.assoc] using congrArg
    (fun a => a ≫ (restrictGodementResolutionIso X φ A).hom.f n ≫
      (((resolutionFunctor R X).obj ((restrict X φ).obj A)).extendXIso
        ComplexShape.embeddingUpNat (i := n)
          (show ComplexShape.embeddingUpNat.f n = ComplexShape.embeddingUpNat.f n from rfl)).inv)
    (nativeFunctorMapComplexExtendIso_coordinate (restrict X φ)
      ((resolutionFunctor S X).obj A) ComplexShape.embeddingUpNat n
      (ComplexShape.embeddingUpNat.f n) rfl)

/-- The inverse total coefficient comparison is normalized on every
actual target summand, by cancellation with its forward comparison. -/
@[reassoc]
theorem restrictGodementTotalIso_inverse_inclusion
    (K : CochainComplex (ModuleSheaf S X) ℤ) (i j n : ℤ)
    (hij : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j) = n) :
    ((integerBicomplexFunctor R X).obj
        (((restrict X φ).mapHomologicalComplex (.up ℤ)).obj K)).ιTotal
          (.up ℤ) i j n hij ≫ (restrictGodementTotalIso X φ K).inv.f n =
      ((restrictIntegerGodementNatIso X φ).inv.app (K.X i)).f j ≫
        (restrict X φ).map
          (((integerBicomplexFunctor S X).obj K).ιTotal (.up ℤ) i j n hij) := by
  let A := (restrictIntegerGodementNatIso X φ).app (K.X i)
  let B := restrictGodementTotalIso X φ K
  let jR : ((integerResolutionFunctor R X).obj ((restrict X φ).obj (K.X i))).X j ⟶
      ((totalResolutionFunctor R X).obj
        (((restrict X φ).mapHomologicalComplex (.up ℤ)).obj K)).X n :=
    ((integerBicomplexFunctor R X).obj
      (((restrict X φ).mapHomologicalComplex (.up ℤ)).obj K)).ιTotal (.up ℤ) i j n hij
  let jS : (restrict X φ).obj (((integerResolutionFunctor S X).obj (K.X i)).X j) ⟶
      (restrict X φ).obj (((totalResolutionFunctor S X).obj K).X n) :=
    (restrict X φ).map
      (((integerBicomplexFunctor S X).obj K).ιTotal (.up ℤ) i j n hij)
  have ht : B.inv.f n ≫ B.hom.f n = 𝟙 _ := by
    simpa only [comp_f, id_f] using congrArg (fun z => z.f n) B.inv_hom_id
  have hi : A.inv.f j ≫ A.hom.f j = 𝟙 _ := by
    simpa only [comp_f, id_f] using congrArg (fun z => z.f j) A.inv_hom_id
  have hj : jS ≫ B.hom.f n = A.hom.f j ≫ jR :=
    restrictGodementTotalIso_inclusion X φ K i j n hij
  apply (cancel_mono (B.hom.f n)).1
  change (jR ≫ B.inv.f n) ≫ B.hom.f n = (A.inv.f j ≫ jS) ≫ B.hom.f n
  have hr : (jR ≫ B.inv.f n) ≫ B.hom.f n = jR := by
    rw [Category.assoc, ht, Category.comp_id]
  have hs : (A.inv.f j ≫ jS) ≫ B.hom.f n = jR := by
    rw [Category.assoc, hj, ← Category.assoc, hi, Category.id_comp]
  exact hr.trans hs.symm

end CodexAIGC.MixedHodge.NativeSheafCoefficients

namespace CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison
open NativeModuleSheaves NativeSheafCoefficients

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

/-- The integer spatial comparison commutes with the original scalar
restriction comparison. Negative degrees use the actual zero extension. -/
theorem integerResolutionMap_restrictScalars {X Y : TopCat} (f : X ⟶ Y)
    (A : ModuleSheaf S X) :
    ((restrict Y φ).mapHomologicalComplex (.up ℤ)).map (integerResolutionMap S f A) ≫
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).mapHomologicalComplex (.up ℤ)).map
          ((restrictIntegerGodementNatIso X φ).hom.app A) =
      ((restrictIntegerGodementNatIso Y φ).hom.app
        ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)) ≫
          integerResolutionMap R f ((restrict X φ).obj A) := by
  apply HomologicalComplex.hom_ext
  intro j
  by_cases hj : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = j
  · obtain ⟨n, rfl⟩ := hj
    have h := congrArg (fun a => a.f n) (resolutionMap_restrictScalars φ f A)
    simp only [comp_f, Functor.mapHomologicalComplex_map_f] at h
    have hc :
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          ((restrict X φ).map
            (((resolutionFunctor S X).obj A).extendXIso ComplexShape.embeddingUpNat (i := n)
              (show ComplexShape.embeddingUpNat.f n = ComplexShape.embeddingUpNat.f n from rfl)).inv) ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          ((restrict X φ).map
            (((resolutionFunctor S X).obj A).extendXIso ComplexShape.embeddingUpNat (i := n)
              (show ComplexShape.embeddingUpNat.f n = ComplexShape.embeddingUpNat.f n from rfl)).hom) = 𝟙 _ :=
      ((restrict X φ ⋙ TopCat.Sheaf.pushforward (ModuleCat R) f).mapIso
        (((resolutionFunctor S X).obj A).extendXIso ComplexShape.embeddingUpNat (i := n)
          (show ComplexShape.embeddingUpNat.f n = ComplexShape.embeddingUpNat.f n from rfl))).inv_hom_id
    simp only [comp_f, Functor.mapHomologicalComplex_map_f,
      integerResolutionMap_f, restrictIntegerGodementNatIso_hom_f,
      Functor.map_comp, restrict_pushforward_map, Category.assoc,
      Iso.inv_hom_id_assoc, reassoc_of% hc, Category.id_comp]
    rw [reassoc_of% h]
    have hs :
        (((resolutionFunctor R Y).obj
          ((restrict Y φ).obj ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A))).extendXIso
            ComplexShape.embeddingUpNat (i := n) rfl).inv ≫
        (((resolutionFunctor R Y).obj
          ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj ((restrict X φ).obj A))).extendXIso
            ComplexShape.embeddingUpNat (i := n) rfl).hom = 𝟙 _ :=
      ((((resolutionFunctor R Y).obj
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj ((restrict X φ).obj A))).extendXIso
          ComplexShape.embeddingUpNat (i := n) rfl)).inv_hom_id
    simp only [reassoc_of% hs, Category.id_comp]
  · exact ((restrict Y φ).map_isZero
      (((resolutionFunctor S Y).obj
        ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A)).isZero_extend_X
          ComplexShape.embeddingUpNat j (fun n hn => hj ⟨n, hn⟩))).eq_of_src _ _

end CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison

#print axioms CodexAIGC.MixedHodge.NativeSheafCoefficients.restrictIntegerGodementNatIso_hom_f
#print axioms CodexAIGC.MixedHodge.NativeSheafCoefficients.restrictGodementTotalIso_inverse_inclusion
#print axioms CodexAIGC.MixedHodge.NativeGodement.DirectImageComparison.integerResolutionMap_restrictScalars
