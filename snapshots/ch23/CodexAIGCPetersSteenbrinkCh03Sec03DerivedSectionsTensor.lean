import CodexAIGCPetersSteenbrinkCh03Sec03SheafTensorCarriers
import CodexAIGCPetersSteenbrinkCh03Sec03SectionsTensor
import CodexAIGCNativeGodementSectionsBoundedFunctor

/-! The map (B–13) on Godement representatives. Tensor the two actual
Godement augmentations and use the ordinary sections tensorator, followed
by the total augmentation on its target. The denominator is kept explicit. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor

open CategoryTheory Comparison NativeModuleSheaves

variable (R : Type) [CommRing R] (X : TopCat)

def tensorBounded (C D : BoundedCochain (ModuleCat R)) : BoundedCochain (ModuleCat R) :=
  ⟨HomologicalComplex.tensorObj C.complex D.complex, by sorry⟩

abbrev godementTensorSource (A B : CochainComplex.Plus (ModuleSheaf R X)) :=
  tensorBounded R ((nativeGodementSectionsBoundedFunctor R X).obj A)
    ((nativeGodementSectionsBoundedFunctor R X).obj B)

abbrev tensorGodementSheaves (A B : CochainComplex.Plus (ModuleSheaf R X)) :=
  tensorPlus R X ((nativeBoundedGodementTotalFunctor R X).obj A)
    ((nativeBoundedGodementTotalFunctor R X).obj B)

/-- The actual comparison from the tensor of the input complexes to the
tensor of their Godement resolutions. -/
def tensorGodementAugmentation (A B : CochainComplex.Plus (ModuleSheaf R X)) :
    tensorPlus R X A B ⟶ tensorGodementSheaves R X A B :=
  tensorPlusMap R X ((nativeBoundedGodementTotalAugmentation R X).app A)
    ((nativeBoundedGodementTotalAugmentation R X).app B)

/-- The numerator of (B–13) is the ordinary sections tensorator on the
two resolutions, followed by sections of the augmentation on the product. -/
def godementTensorNumerator (A B : CochainComplex.Plus (ModuleSheaf R X)) :
    godementTensorSource R X A B ⟶
      (nativeGodementSectionsBoundedFunctor R X).obj (tensorGodementSheaves R X A B) := by
  let G := nativeBoundedGodementTotalFunctor R X
  let T := tensorGodementSheaves R X A B
  let S := cochainSections R X
  change HomologicalComplex.tensorObj (S.obj (G.obj A).obj) (S.obj (G.obj B).obj) ⟶ S.obj (G.obj T).obj
  exact cochainSectionsTensor R X (G.obj A).obj (G.obj B).obj ≫
    S.map ((nativeBoundedGodementTotalAugmentation R X).app T).hom

def godementTensorDenominator (A B : CochainComplex.Plus (ModuleSheaf R X)) :
    (nativeGodementSectionsBoundedFunctor R X).obj (tensorPlus R X A B) ⟶
      (nativeGodementSectionsBoundedFunctor R X).obj (tensorGodementSheaves R X A B) :=
  (nativeGodementSectionsBoundedFunctor R X).map (tensorGodementAugmentation R X A B)

/-- The required denominator is invertible whenever tensoring the two
actual augmentations preserves their quasi-isomorphism. Over a field
this follows from stalkwise exactness of the bounded below totals. -/
theorem tensorGodementAugmentation_quasiIso_of_field (K : Type) [Field K]
    (A B : CochainComplex.Plus (ModuleSheaf K X)) :
    QuasiIso (tensorGodementAugmentation K X A B).hom := by
  sorry

/-- The explicit left-fraction realization of (B–13) in the ordinary
derived category, with its natural numerator and denominator. -/
def derivedSectionsTensorComparison (A B : CochainComplex.Plus (ModuleSheaf R X))
    (h : QuasiIso (tensorGodementAugmentation R X A B).hom) :
    let W := BoundedCochain.quasiIso (ModuleCat R)
    W.Q.obj (godementTensorSource R X A B) ⟶
      W.Q.obj ((nativeGodementSectionsBoundedFunctor R X).obj (tensorPlus R X A B)) := by
  let W := BoundedCochain.quasiIso (ModuleCat R)
  let d := godementTensorDenominator R X A B
  letI : IsIso (W.Q.map d) := Localization.inverts W.Q W d
    (nativeGodementSectionsBoundedFunctor_quasiIso R X (tensorGodementAugmentation R X A B) h)
  exact W.Q.map (godementTensorNumerator R X A B) ≫ inv (W.Q.map d)

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SheafTensor
