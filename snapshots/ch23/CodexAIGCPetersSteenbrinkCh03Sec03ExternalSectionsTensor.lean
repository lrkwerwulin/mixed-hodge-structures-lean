import CodexAIGCPetersSteenbrinkCh03Sec03DerivedSectionsTensor
import CodexAIGCPetersSteenbrinkCh03Sec03TensorPullback
import CodexAIGCNativeGodementCrossSpaceResolution
import CodexAIGCNativeGlobalSectionsScalarComparison

/-! The external (B–13) is the product of the two actual pullbacks on
Godement sections followed by the internal derived sections tensor. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor

open CategoryTheory Comparison NativeModuleSheaves NativeSheafCoefficients NativeGodement Opposite TopologicalSpace

variable (R : Type) [CommRing R] {X Y : TopCat} (p : X ⟶ Y)

private def godementColumnPullback (A : ModuleSheaf R Y) (j : ℕ) :
    (nativeGlobalSections R Y).obj (((resolutionFunctor R Y).obj A).X j) ⟶
      (nativeGlobalSections R X).obj
        (((resolutionFunctor R X).obj ((TopCat.Sheaf.pullback (ModuleCat R) p).obj A)).X j) := by
  let B := (TopCat.Sheaf.pullback (ModuleCat R) p).obj A
  let u := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) p).unit.app A
  let g := (resolutionOverMap R p A B u).f j
  let D := ((resolutionFunctor R X).obj B).X j
  let e : ((TopCat.Sheaf.pushforward (ModuleCat R) p).obj D).obj.obj (op (⊤ : Opens Y)) ≅
      D.obj.obj (op (⊤ : Opens X)) := eqToIso (by
        change D.obj.obj (op ((Opens.map p).obj ⊤)) = D.obj.obj (op ⊤)
        congr 2)
  exact (globalSectionsWholeIso Y R).hom.app _ ≫ g.hom.app _ ≫ e.hom ≫
    (globalSectionsWholeIso X R).inv.app _

private def godementTotalInclusion (T : TopCat)
    (A : CochainComplex.Plus (ModuleSheaf R T)) (i : ℤ) (j : ℕ) (n : ℤ) (h : i+(j : ℤ)=n) :
    ((resolutionFunctor R T).obj (A.obj.X i)).X j ⟶
      ((nativeBoundedGodementTotalFunctor R T).obj A).obj.X n :=
  (((resolutionFunctor R T).obj (A.obj.X i)).extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f j = (j : ℤ) from rfl)).inv ≫
  ((integerBicomplexFunctor R T).obj A.obj).ιTotal (.up ℤ) i (j : ℤ) n h

/-- Pullback on total Godement sections, normalized by the actual
Godement map on every original cochain term and resolution degree. -/
theorem exists_godementSectionsPullback (A : CochainComplex.Plus (ModuleSheaf R Y)) :
    let B := (pullbackPlusFunctor R p).obj A
    ∃! u : (nativeGodementSectionsBoundedFunctor R Y).obj A ⟶
        (nativeGodementSectionsBoundedFunctor R X).obj B,
      ∀ (i : ℤ) (j : ℕ) (n : ℤ) (h : i+(j : ℤ)=n),
        (nativeGlobalSections R Y).map (godementTotalInclusion R Y A i j n h) ≫ u.f n =
          godementColumnPullback R p (A.obj.X i) j ≫
            (nativeGlobalSections R X).map (godementTotalInclusion R X B i j n h) := by
  sorry

def godementSectionsPullback (A : CochainComplex.Plus (ModuleSheaf R Y)) :=
  Classical.choose (exists_godementSectionsPullback R p A)

variable (X Y)

private abbrev productSpace := TopCat.of (X × Y)

abbrev externalGodementSource (A : CochainComplex.Plus (ModuleSheaf R X))
    (B : CochainComplex.Plus (ModuleSheaf R Y)) :=
  tensorBounded R ((nativeGodementSectionsBoundedFunctor R X).obj A)
    ((nativeGodementSectionsBoundedFunctor R Y).obj B)

/-- Example 3.21, on any original-coefficient representative for
which the product of the two pulled-back augmentations is a quasi-isomorphism. -/
def externalDerivedSectionsTensor (A : CochainComplex.Plus (ModuleSheaf R X))
    (B : CochainComplex.Plus (ModuleSheaf R Y))
    (h : QuasiIso (tensorGodementAugmentation R (productSpace X Y)
      ((pullbackPlusFunctor R (firstProjection X Y)).obj A)
      ((pullbackPlusFunctor R (secondProjection X Y)).obj B)).hom) :
    let W := BoundedCochain.quasiIso (ModuleCat R)
    W.Q.obj (externalGodementSource R X Y A B) ⟶
      W.Q.obj ((nativeGodementSectionsBoundedFunctor R (productSpace X Y)).obj (externalPlus R X Y A B)) := by
  let W := BoundedCochain.quasiIso (ModuleCat R)
  let p₁ := firstProjection X Y
  let p₂ := secondProjection X Y
  let u := godementSectionsPullback R p₁ A
  let v := godementSectionsPullback R p₂ B
  exact W.Q.map (show externalGodementSource R X Y A B ⟶
      godementTensorSource R (productSpace X Y) ((pullbackPlusFunctor R p₁).obj A)
        ((pullbackPlusFunctor R p₂).obj B) from HomologicalComplex.tensorHom u v) ≫
    derivedSectionsTensorComparison R (productSpace X Y) _ _ h

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
