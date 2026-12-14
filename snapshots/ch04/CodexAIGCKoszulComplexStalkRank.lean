import CodexAIGCExponentialCokernelStalkRank
import CodexAIGCKoszulIntersectionCohomology
import CodexAIGCNativeSheafScalarStalkIso
import CodexAIGCNativeSheafCoefficientComplexFunctors
import CodexAIGCNativeFlatSheafExtension
import CodexAIGCNativeScalarExtensionTensor
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! SOURCE CANDIDATE, NOT NATIVE-CHECKED.
Finite rank of the actual complexified finite Koszul cohomology stalks.
Reuse the original proved algebraic cohomology object formula. Exact scalar
extension commutes with homology, and the already proved native stalk
comparison identifies its stalk with the actual complex tensor product.
No finite/infinitary logarithmic Phi quasi-isomorphism is imported as an
input, and this module imports no Sec04Koszul theorem interface.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct

namespace CodexAIGC.KoszulComplexStalkRank
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04 AdaptedChartActiveComponents
attribute [local instance] Classical.propDecidable

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

abbrev rationalStalk (p q : ℕ) (x : X.space) :=
  moduleSheafStalk ℚ ((koszulComplex D p).homology (q : ℤ)) x

abbrev complexStalk (p q : ℕ) (x : X.space) :=
  moduleSheafStalk ℂ
    (((extendComplex X.space (algebraMap ℚ ℂ)).obj (koszulComplex D p)).homology
      (q : ℤ)) x

def rationalNormalizationIso (p q : ℕ) (hq : q ≤ p) (x : X.space) :
    rationalStalk D p q x ≅ moduleSheafStalk ℚ
      ((TopCat.Sheaf.pushforward (ModuleCat ℚ) (multipleIntersectionModel D q).map).obj
        (constantSheaf ℚ (multipleIntersectionModel D q).analytic.space)) x :=
  (NativeSheafScalarStalkIso.stalk X.space ℚ x).mapIso
    (Classical.choice (KoszulIntersectionCohomology.formula D p q hq))

theorem rational_finite (p q : ℕ) (hq : q ≤ p) (x : X.space) :
    Module.Finite ℚ (rationalStalk D p q x) := by
  letI := ExponentialCokernelStalkRank.normalization_finite D ℚ q x
  let e := (rationalNormalizationIso D p q hq x).toLinearEquiv.symm
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem rational_finrank (p q : ℕ) (hq : q ≤ p) (x : X.space) :
    Module.finrank ℚ (rationalStalk D p q x) =
      (ExponentialCokernelStalkRank.activeComponents D x).card.choose q :=
  (rationalNormalizationIso D p q hq x).toLinearEquiv.finrank_eq.trans
    (ExponentialCokernelStalkRank.normalization_finrank D ℚ q x)

def extendedHomologyIso (C : CochainComplex (ModuleSheaf ℚ X.space) ℤ) (n : ℤ) :
    ((extendComplex X.space (algebraMap ℚ ℂ)).obj C).homology n ≅
      (extend X.space (algebraMap ℚ ℂ)).obj (C.homology n) := by
  let E := extend X.space (algebraMap ℚ ℂ)
  letI : E.PreservesHomology := nativeFlatExtension_preservesHomology X.space
    (algebraMap ℚ ℂ) (RingHom.flat_algebraMap_iff.mpr inferInstance)
  change ((C.sc n).map E).homology ≅ E.obj ((C.sc n).homology)
  exact (C.sc n).mapHomologyIso E

def complexTensorIso (p q : ℕ) (x : X.space) :
    complexStalk D p q x ≅ ModuleCat.of ℂ (ℂ ⊗[ℚ] rationalStalk D p q x) :=
  (NativeSheafScalarStalkIso.stalk X.space ℂ x).mapIso
      (extendedHomologyIso (koszulComplex D p) (q : ℤ)) ≪≫
    (NativeSheafScalarStalkIso.iso X.space (algebraMap ℚ ℂ) x
      ((koszulComplex D p).homology (q : ℤ))).symm ≪≫
    (MixedHodge.NativeScalarExtension.tensorEquiv (R := ℚ) (S := ℂ)
      (rationalStalk D p q x)).toModuleIso

theorem complex_finite (p q : ℕ) (hq : q ≤ p) (x : X.space) :
    Module.Finite ℂ (complexStalk D p q x) := by
  letI := rational_finite D p q hq x
  let e := (complexTensorIso D p q x).toLinearEquiv.symm
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem complex_finrank (p q : ℕ) (hq : q ≤ p) (x : X.space) :
    Module.finrank ℂ (complexStalk D p q x) =
      (ExponentialCokernelStalkRank.activeComponents D x).card.choose q := by
  letI := rational_finite D p q hq x
  calc
    _ = Module.finrank ℂ (ℂ ⊗[ℚ] rationalStalk D p q x) :=
      (complexTensorIso D p q x).toLinearEquiv.finrank_eq
    _ = Module.finrank ℚ (rationalStalk D p q x) := Module.finrank_baseChange
    _ = _ := rational_finrank D p q hq x

theorem complex_finrank_activeFaces (p q : ℕ) (hq : q ≤ p) (x : X.space)
    (c : AdaptedChart D.component x) :
    Module.finrank ℂ (complexStalk D p q x) = (activeFaces c q).card := by
  have hc : (ExponentialCokernelStalkRank.activeComponents D x).card = Fintype.card (ComponentAt D x) :=
    (Fintype.card_subtype _).symm
  rw [complex_finrank D p q hq x, hc, activeFaces_card_components]

end CodexAIGC.KoszulComplexStalkRank

#print axioms CodexAIGC.KoszulComplexStalkRank.rationalNormalizationIso
#print axioms CodexAIGC.KoszulComplexStalkRank.rational_finite
#print axioms CodexAIGC.KoszulComplexStalkRank.rational_finrank
#print axioms CodexAIGC.KoszulComplexStalkRank.extendedHomologyIso
#print axioms CodexAIGC.KoszulComplexStalkRank.complexTensorIso
#print axioms CodexAIGC.KoszulComplexStalkRank.complex_finite
#print axioms CodexAIGC.KoszulComplexStalkRank.complex_finrank
#print axioms CodexAIGC.KoszulComplexStalkRank.complex_finrank_activeFaces
