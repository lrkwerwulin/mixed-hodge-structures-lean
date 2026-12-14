import CodexAIGCPetersSteenbrinkCh03Sec03GodementStatements
import CodexAIGCPetersSteenbrinkCh03Sec03OrdinaryTensor
import CodexAIGCPetersSteenbrinkCh03Sec03SheafTensorStatements
import CodexAIGCPetersSteenbrinkCh03Sec03ExternalTensorStatements
import CodexAIGCGeneralMixedHodgeComplexMorphisms
import CodexAIGCFiltrationSpectralDegeneration

/-! The actual (B–13) on each coefficient layer is realized by a
single left fraction of morphisms of mixed Hodge complexes. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03

open CategoryTheory Comparison NativeModuleSheaves NativeSheafFilteredComplexData

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
local notation "L" => CanonicalRationalization.Carrier R

private def nativeUnderlying (A : BoundedNativeBifilteredCochain) : BoundedCochain (ModuleCat ℂ) :=
  ⟨A.bifiltered.complex, A.boundedBelow⟩

private def nativeHodgeAsWeight (A : BoundedNativeBifilteredCochain) : BoundedWeightedCochain ℂ :=
  ⟨A.bifiltered.filtrationSpectralComplex, A.boundedBelow⟩

private def nativeHodgeWeightedMap {A B : BoundedNativeBifilteredCochain}
    (f : BoundedNativeBifilteredCochain.Hom A B) : nativeHodgeAsWeight A ⟶ nativeHodgeAsWeight B :=
  ⟨f.chain, fun i a => f.filtration_preserves i (-a)⟩

def leftFractionMorphism {K : Type} [CommRing K] {A B P : BoundedCochain (ModuleCat K)}
    (n : A ⟶ P) (d : B ⟶ P) (hd : BoundedCochain.quasiIso _ d) :
    (BoundedCochain.quasiIso (ModuleCat K)).Q.obj A ⟶
      (BoundedCochain.quasiIso (ModuleCat K)).Q.obj B := by
  let W := BoundedCochain.quasiIso (ModuleCat K)
  letI : IsIso (W.Q.map d) := Localization.inverts W.Q W d hd
  exact W.Q.map n ≫ inv (W.Q.map d)

structure MixedCupProductFraction (A B : GeneralCoefficientMixedHodgeComplex R) where
  target : GeneralCoefficientMixedHodgeComplex R
  numerator : GeneralCoefficientMixedHodgeComplex.Hom A target
  denominator : GeneralCoefficientMixedHodgeComplex.Hom B target
  original_quasiIso : BoundedCochain.quasiIso _ denominator.source
  rationalized_quasiIso : QuasiIso denominator.rationalized.chainMap
  rationalized_filtered : BoundedWeightedCochain.filteredQuasiIso denominator.rationalized
  native_quasiIso : QuasiIso denominator.native.chain
  native_weighted : BoundedWeightedCochain.filteredQuasiIso denominator.native.toWeighted
  native_hodge : BoundedWeightedCochain.filteredQuasiIso (nativeHodgeWeightedMap denominator.native)

/-- A necessary condition for a fraction of strict diagram morphisms.
It rules out using differently padded comparison words at the two ends. -/
theorem MixedCupProductFraction.comparisonShapes {A B : GeneralCoefficientMixedHodgeComplex R}
    (P : MixedCupProductFraction A B) :
    A.firstComparison.shape = B.firstComparison.shape ∧
      A.secondComparison.shape = B.secondComparison.shape :=
  ⟨P.numerator.firstComparison.shape_eq.trans P.denominator.firstComparison.shape_eq.symm,
    P.numerator.secondComparison.shape_eq.trans P.denominator.secondComparison.shape_eq.symm⟩

def MixedCupProductFraction.originalMap {A B : GeneralCoefficientMixedHodgeComplex R}
    (P : MixedCupProductFraction A B) :=
  leftFractionMorphism P.numerator.source P.denominator.source P.original_quasiIso

def MixedCupProductFraction.rationalizedMap {A B : GeneralCoefficientMixedHodgeComplex R}
    (P : MixedCupProductFraction A B) :=
  leftFractionMorphism (BoundedWeightedCochain.forget.map P.numerator.rationalized)
    (BoundedWeightedCochain.forget.map P.denominator.rationalized) P.rationalized_quasiIso

def MixedCupProductFraction.nativeMap {A B : GeneralCoefficientMixedHodgeComplex R}
    (P : MixedCupProductFraction A B) :=
  leftFractionMorphism (A := nativeUnderlying A.native) (B := nativeUnderlying B.native)
    (P := nativeUnderlying P.target.native) P.numerator.native.chain P.denominator.native.chain P.native_quasiIso

/-- Equality of actual derived arrows after the indicated carrier
identifications. This is used for each of the three layers. -/
def RealizesCupProduct {K : Type} [CommRing K] {A B C D : BoundedCochain (ModuleCat K)}
    (u : (BoundedCochain.quasiIso (ModuleCat K)).Q.obj A ⟶ (BoundedCochain.quasiIso (ModuleCat K)).Q.obj B)
    (v : (BoundedCochain.quasiIso (ModuleCat K)).Q.obj C ⟶ (BoundedCochain.quasiIso (ModuleCat K)).Q.obj D) : Prop :=
  ∃ (source_eq : A = C) (target_eq : B = D),
    let Q := (BoundedCochain.quasiIso (ModuleCat K)).Q
    u ≫ Q.map (eqToHom target_eq) = Q.map (eqToHom source_eq) ≫ v

open SheafTensor

/-- The ordinary cup for three concrete Godement layers of an
internal or external product, with the given actual comparison maps. -/
structure DerivedCupProductLayers (A B : GeneralCoefficientMixedHodgeComplex R) where
  originalSource : BoundedCochain (ModuleCat R)
  originalTarget : BoundedCochain (ModuleCat R)
  original : (BoundedCochain.quasiIso (ModuleCat R)).Q.obj originalSource ⟶
    (BoundedCochain.quasiIso (ModuleCat R)).Q.obj originalTarget
  rationalizedSource : BoundedCochain (ModuleCat L)
  rationalizedTarget : BoundedCochain (ModuleCat L)
  rationalized : (BoundedCochain.quasiIso (ModuleCat L)).Q.obj rationalizedSource ⟶
    (BoundedCochain.quasiIso (ModuleCat L)).Q.obj rationalizedTarget
  nativeSource : BoundedCochain (ModuleCat ℂ)
  nativeTarget : BoundedCochain (ModuleCat ℂ)
  native : (BoundedCochain.quasiIso (ModuleCat ℂ)).Q.obj nativeSource ⟶
    (BoundedCochain.quasiIso (ModuleCat ℂ)).Q.obj nativeTarget

def DerivedCupProductLayers.Realized {A B : GeneralCoefficientMixedHodgeComplex R}
    (U : DerivedCupProductLayers A B) : Prop :=
  ∃ P : MixedCupProductFraction A B,
    RealizesCupProduct P.originalMap U.original ∧
    RealizesCupProduct P.rationalizedMap U.rationalized ∧
    RealizesCupProduct P.nativeMap U.native

/-- Lemma 3.20(3), over any representative for which the original
cup denominator and the stated product finiteness conditions hold. -/
theorem lemma_3_20_3_cupProduct (X : TopCat) (A B : NativeGeneralSheafMixedHodgeComplex R X)
    (tensor : NativeGeneralSheafMixedHodgeComplex R X)
    (original_eq : tensor.source = tensorPlus R X A.source B.source)
    (weight_eq : tensor.rationalized = weightedTensor L X A.rationalized B.rationalized)
    (native_eq : tensor.native = bifilteredTensor ℂ X A.native B.native)
    (alpha : HEq tensor.firstComparison (sheafFirstTensorComparison X A B))
    (beta : HEq tensor.secondComparison (sheafSecondTensorComparison X A B))
    (h : QuasiIso (tensorGodementAugmentation R X A.source B.source).hom)
    (finite : ∀ n : ℤ, Module.Finite R ((OrdinaryTensor.total
      (godementOriginal R X A) (godementOriginal R X B)).complex.homology n)) :
    let S := OrdinaryTensor.lemma_3_20_2_tensor (godementMixedHodgeComplex R X A) (godementMixedHodgeComplex R X B)
      finite
    let T := godementMixedHodgeComplex R X tensor
    let U : DerivedCupProductLayers S T := {
      originalSource := godementTensorSource R X A.source B.source
      originalTarget := (nativeGodementSectionsBoundedFunctor R X).obj (tensorPlus R X A.source B.source)
      original := derivedSectionsTensorComparison R X A.source B.source h
      rationalizedSource := godementTensorSource L X A.rationalized.toPlus B.rationalized.toPlus
      rationalizedTarget := (nativeGodementSectionsBoundedFunctor L X).obj
        (tensorPlus L X A.rationalized.toPlus B.rationalized.toPlus)
      rationalized := derivedSectionsTensorComparison L X A.rationalized.toPlus B.rationalized.toPlus
        (tensorGodementAugmentation_quasiIso_of_field X L _ _)
      nativeSource := godementTensorSource ℂ X A.native.weightFrontend.toPlus B.native.weightFrontend.toPlus
      nativeTarget := (nativeGodementSectionsBoundedFunctor ℂ X).obj
        (tensorPlus ℂ X A.native.weightFrontend.toPlus B.native.weightFrontend.toPlus)
      native := derivedSectionsTensorComparison ℂ X A.native.weightFrontend.toPlus B.native.weightFrontend.toPlus
        (tensorGodementAugmentation_quasiIso_of_field X ℂ _ _) }
    U.Realized := by
  sorry

/-- The external cup uses the two actual Godement pullbacks, followed
by the internal comparison on the product space. -/
theorem example_3_21_cupProduct (X Y : TopCat)
    (A : NativeGeneralSheafMixedHodgeComplex R X) (B : NativeGeneralSheafMixedHodgeComplex R Y)
    (tensor : NativeGeneralSheafMixedHodgeComplex R (TopCat.of (X × Y)))
    (original_eq : tensor.source = externalPlus R X Y A.source B.source)
    (weight_eq : tensor.rationalized = externalWeighted L X Y A.rationalized B.rationalized)
    (native_eq : tensor.native = externalBifiltered ℂ X Y A.native B.native)
    (alpha : HEq tensor.firstComparison (externalFirstTensorComparison A B))
    (beta : HEq tensor.secondComparison (externalSecondTensorComparison A B))
    (h : QuasiIso (tensorGodementAugmentation R (TopCat.of (X × Y))
      ((pullbackPlusFunctor R (firstProjection X Y)).obj A.source)
      ((pullbackPlusFunctor R (secondProjection X Y)).obj B.source)).hom)
    (finite : ∀ n : ℤ, Module.Finite R ((OrdinaryTensor.total
      (godementOriginal R X A) (godementOriginal R Y B)).complex.homology n)) :
    let S := OrdinaryTensor.lemma_3_20_2_tensor (godementMixedHodgeComplex R X A) (godementMixedHodgeComplex R Y B)
      finite
    let T := godementMixedHodgeComplex R (TopCat.of (X × Y)) tensor
    let U : DerivedCupProductLayers S T := {
      originalSource := externalGodementSource R X Y A.source B.source
      originalTarget := (nativeGodementSectionsBoundedFunctor R (TopCat.of (X × Y))).obj
        (externalPlus R X Y A.source B.source)
      original := externalDerivedSectionsTensor R X Y A.source B.source h
      rationalizedSource := externalGodementSource L X Y A.rationalized.toPlus B.rationalized.toPlus
      rationalizedTarget := (nativeGodementSectionsBoundedFunctor L (TopCat.of (X × Y))).obj
        (externalPlus L X Y A.rationalized.toPlus B.rationalized.toPlus)
      rationalized := externalDerivedSectionsTensor L X Y A.rationalized.toPlus B.rationalized.toPlus
        (tensorGodementAugmentation_quasiIso_of_field (TopCat.of (X × Y)) L _ _)
      nativeSource := externalGodementSource ℂ X Y A.native.weightFrontend.toPlus B.native.weightFrontend.toPlus
      nativeTarget := (nativeGodementSectionsBoundedFunctor ℂ (TopCat.of (X × Y))).obj
        (externalPlus ℂ X Y A.native.weightFrontend.toPlus B.native.weightFrontend.toPlus)
      native := externalDerivedSectionsTensor ℂ X Y A.native.weightFrontend.toPlus B.native.weightFrontend.toPlus
        (tensorGodementAugmentation_quasiIso_of_field (TopCat.of (X × Y)) ℂ _ _) }
    U.Realized := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03
