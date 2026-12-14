import CodexAIGCPetersSteenbrinkCh03Sec03CupProductMorphism

/-! Source-facing statements of 3.20 and 3.21.

The universal printed claims are encoded as propositions, not asserted as
theorems. They are too broad for the representatives allowed by 3.13.
The corrected constructions below state every additional hypothesis and
return the actual coefficient complexes, W/F, comparison arrows and B-13.
In particular no target mixed Hodge complex is supplied by the caller.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SourceTensor
open CategoryTheory NativeModuleSheaves NativeSheafCoefficients NativeSheafFilteredComplexData
open SheafTensor

variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
variable {X Y : TopCat}
local notation "L" => CanonicalRationalization.Carrier R

/-- All the data prescribed by 3.20(1), including the two actual
tensor comparisons. This is the conclusion, not an extra hypothesis. -/
structure InternalTensorPresentation (A B : NativeGeneralSheafMixedHodgeComplex R X) where
  mixed : NativeGeneralSheafMixedHodgeComplex R X
  original : mixed.source = tensorPlus R X A.source B.source
  weight : mixed.rationalized = weightedTensor L X A.rationalized B.rationalized
  native : mixed.native = bifilteredTensor ℂ X A.native B.native
  alpha : HEq mixed.firstComparison (sheafFirstTensorComparison X A B)
  beta : HEq mixed.secondComparison (sheafSecondTensorComparison X A B)

/-- Exact universal quantifier pattern of the printed 3.20(1).
No Künneth or finiteness assumption has been silently added. No proof
of this overbroad printed claim is introduced. -/
def printed_3_20_1_statement (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R] (X : TopCat) : Prop :=
  ∀ A B : NativeGeneralSheafMixedHodgeComplex R X, Nonempty (InternalTensorPresentation A B)

/-- Sufficient admissibility conditions for the corrected sheaf tensor.
These are genuine derived comparisons on the given weight grades. -/
structure InternalTensorAdmissibility (A B : NativeGeneralSheafMixedHodgeComplex R X) where
  rational : IsGradedGlobalTensor L X A.rationalized B.rationalized
  complex : IsGradedGlobalTensor ℂ X A.native.weightFrontend B.native.weightFrontend
  filtered : IsFilteredGradedGlobalTensor X A.native B.native complex
  finite : ∀ n : ℤ, Module.Finite R ((hypercohomologyComparisonFunctor X R n).obj
    (tensorPlus R X A.source B.source))

def corrected_3_20_1 (A B : NativeGeneralSheafMixedHodgeComplex R X)
    (h : InternalTensorAdmissibility A B) : InternalTensorPresentation A B where
  mixed := lemma_3_20_1_sheafTensor A B h.rational h.complex h.filtered h.finite
  original := rfl
  weight := rfl
  native := rfl
  alpha := HEq.rfl
  beta := HEq.rfl

def internalCupLayers (A B : NativeGeneralSheafMixedHodgeComplex R X)
    (P : InternalTensorPresentation A B)
    (h : QuasiIso (tensorGodementAugmentation R X A.source B.source).hom)
    (finite : ∀ n : ℤ, Module.Finite R ((OrdinaryTensor.total
      (godementOriginal R X A) (godementOriginal R X B)).complex.homology n)) :
    DerivedCupProductLayers
      (OrdinaryTensor.lemma_3_20_2_tensor (godementMixedHodgeComplex R X A)
        (godementMixedHodgeComplex R X B) finite)
      (godementMixedHodgeComplex R X P.mixed) where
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
    (tensorGodementAugmentation_quasiIso_of_field X ℂ _ _)

/-- Full internal B-13, with the same tensor object and one mixed
fraction realizing the prescribed map on each of the three layers. -/
structure InternalCupPresentation (A B : NativeGeneralSheafMixedHodgeComplex R X) where
  tensor : InternalTensorPresentation A B
  augmentation : QuasiIso (tensorGodementAugmentation R X A.source B.source).hom
  finite : ∀ n : ℤ, Module.Finite R ((OrdinaryTensor.total
    (godementOriginal R X A) (godementOriginal R X B)).complex.homology n)
  realizes : (internalCupLayers A B tensor augmentation finite).Realized

def printed_3_20_3_statement (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R] (X : TopCat) : Prop :=
  ∀ A B : NativeGeneralSheafMixedHodgeComplex R X, Nonempty (InternalCupPresentation A B)

/-- The ordinary-complex clause keeps the SAME total tensor at the
original coefficients and both filtered layers. Finiteness is an output
of the printed universal claim, not an unmentioned premise. -/
structure OrdinaryTensorPresentation (A B : GeneralCoefficientMixedHodgeComplex R) where
  finite : ∀ n : ℤ, Module.Finite R ((OrdinaryTensor.total A.source B.source).complex.homology n)
  mixed : GeneralCoefficientMixedHodgeComplex R
  original : mixed.source = OrdinaryTensor.total A.source B.source
  weight : mixed.rationalized = OrdinaryTensor.weighted A.rationalized B.rationalized
  native : mixed.native = OrdinaryTensor.bifiltered A.native B.native
  alpha : HEq mixed.firstComparison
    (OrdinaryTensor.lemma_3_20_2_tensor A B finite).firstComparison
  beta : HEq mixed.secondComparison
    (OrdinaryTensor.lemma_3_20_2_tensor A B finite).secondComparison

def printed_3_20_2_tensor_statement (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R] : Prop :=
  ∀ A B : GeneralCoefficientMixedHodgeComplex R, Nonempty (OrdinaryTensorPresentation A B)

def corrected_3_20_2_tensor (A B : GeneralCoefficientMixedHodgeComplex R)
    (finite : ∀ n : ℤ, Module.Finite R ((OrdinaryTensor.total A.source B.source).complex.homology n)) :
    OrdinaryTensorPresentation A B where
  finite := finite
  mixed := OrdinaryTensor.lemma_3_20_2_tensor A B finite
  original := rfl
  weight := rfl
  native := rfl
  alpha := HEq.rfl
  beta := HEq.rfl

/-- Usable corrected 3.20(3): the target tensor MHC is CONSTRUCTED
from admissibility, rather than requested as input. -/
def corrected_3_20_3 (A B : NativeGeneralSheafMixedHodgeComplex R X)
    (hT : InternalTensorAdmissibility A B)
    (h : QuasiIso (tensorGodementAugmentation R X A.source B.source).hom)
    (finite : ∀ n : ℤ, Module.Finite R ((OrdinaryTensor.total
      (godementOriginal R X A) (godementOriginal R X B)).complex.homology n)) :
    InternalCupPresentation A B where
  tensor := corrected_3_20_1 A B hT
  augmentation := h
  finite := finite
  realizes := lemma_3_20_3_cupProduct X A B (corrected_3_20_1 A B hT).mixed
    (corrected_3_20_1 A B hT).original (corrected_3_20_1 A B hT).weight
    (corrected_3_20_1 A B hT).native (corrected_3_20_1 A B hT).alpha
    (corrected_3_20_1 A B hT).beta h finite

structure ExternalTensorPresentation (A : NativeGeneralSheafMixedHodgeComplex R X)
    (B : NativeGeneralSheafMixedHodgeComplex R Y) where
  mixed : NativeGeneralSheafMixedHodgeComplex R (TopCat.of (X × Y))
  original : mixed.source = externalPlus R X Y A.source B.source
  weight : mixed.rationalized = externalWeighted L X Y A.rationalized B.rationalized
  native : mixed.native = externalBifiltered ℂ X Y A.native B.native
  alpha : HEq mixed.firstComparison (externalFirstTensorComparison A B)
  beta : HEq mixed.secondComparison (externalSecondTensorComparison A B)

structure ExternalTensorAdmissibility (A : NativeGeneralSheafMixedHodgeComplex R X)
    (B : NativeGeneralSheafMixedHodgeComplex R Y) where
  rational : IsExternalGradedGlobalTensor L X Y A.rationalized B.rationalized
  complex : IsExternalGradedGlobalTensor ℂ X Y A.native.weightFrontend B.native.weightFrontend
  filtered : IsFilteredExternalGlobalTensor X Y A.native B.native complex
  finite : ∀ n : ℤ, Module.Finite R
    ((hypercohomologyComparisonFunctor (TopCat.of (X × Y)) R n).obj (externalPlus R X Y A.source B.source))

def corrected_3_21_tensor (A : NativeGeneralSheafMixedHodgeComplex R X)
    (B : NativeGeneralSheafMixedHodgeComplex R Y) (h : ExternalTensorAdmissibility A B) :
    ExternalTensorPresentation A B where
  mixed := example_3_21_externalProduct X Y A B h.rational h.complex h.filtered h.finite
  original := rfl
  weight := rfl
  native := rfl
  alpha := HEq.rfl
  beta := HEq.rfl

def externalCupLayers (A : NativeGeneralSheafMixedHodgeComplex R X)
    (B : NativeGeneralSheafMixedHodgeComplex R Y) (P : ExternalTensorPresentation A B)
    (h : QuasiIso (tensorGodementAugmentation R (TopCat.of (X × Y))
      ((pullbackPlusFunctor R (firstProjection X Y)).obj A.source)
      ((pullbackPlusFunctor R (secondProjection X Y)).obj B.source)).hom)
    (finite : ∀ n : ℤ, Module.Finite R ((OrdinaryTensor.total
      (godementOriginal R X A) (godementOriginal R Y B)).complex.homology n)) :
    DerivedCupProductLayers
      (OrdinaryTensor.lemma_3_20_2_tensor (godementMixedHodgeComplex R X A)
        (godementMixedHodgeComplex R Y B) finite)
      (godementMixedHodgeComplex R (TopCat.of (X × Y)) P.mixed) where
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
    (tensorGodementAugmentation_quasiIso_of_field (TopCat.of (X × Y)) ℂ _ _)

structure ExternalCupPresentation (A : NativeGeneralSheafMixedHodgeComplex R X)
    (B : NativeGeneralSheafMixedHodgeComplex R Y) where
  tensor : ExternalTensorPresentation A B
  augmentation : QuasiIso (tensorGodementAugmentation R (TopCat.of (X × Y))
    ((pullbackPlusFunctor R (firstProjection X Y)).obj A.source)
    ((pullbackPlusFunctor R (secondProjection X Y)).obj B.source)).hom
  finite : ∀ n : ℤ, Module.Finite R ((OrdinaryTensor.total
    (godementOriginal R X A) (godementOriginal R Y B)).complex.homology n)
  realizes : (externalCupLayers A B tensor augmentation finite).Realized

def printed_3_21_statement (R : Subring ℝ) [IsNoetherianRing R]
    [CanonicalRationalization.HasField R] (X Y : TopCat) : Prop :=
  ∀ (A : NativeGeneralSheafMixedHodgeComplex R X) (B : NativeGeneralSheafMixedHodgeComplex R Y),
    Nonempty (ExternalCupPresentation A B)

def corrected_3_21 (A : NativeGeneralSheafMixedHodgeComplex R X)
    (B : NativeGeneralSheafMixedHodgeComplex R Y) (hT : ExternalTensorAdmissibility A B)
    (h : QuasiIso (tensorGodementAugmentation R (TopCat.of (X × Y))
      ((pullbackPlusFunctor R (firstProjection X Y)).obj A.source)
      ((pullbackPlusFunctor R (secondProjection X Y)).obj B.source)).hom)
    (finite : ∀ n : ℤ, Module.Finite R ((OrdinaryTensor.total
      (godementOriginal R X A) (godementOriginal R Y B)).complex.homology n)) :
    ExternalCupPresentation A B where
  tensor := corrected_3_21_tensor A B hT
  augmentation := h
  finite := finite
  realizes := example_3_21_cupProduct X Y A B (corrected_3_21_tensor A B hT).mixed
    (corrected_3_21_tensor A B hT).original (corrected_3_21_tensor A B hT).weight
    (corrected_3_21_tensor A B hT).native (corrected_3_21_tensor A B hT).alpha
    (corrected_3_21_tensor A B hT).beta h finite

end CodexAIGC.MixedHodge.PetersSteenbrink.Sec03_03.SourceTensor
