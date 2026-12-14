import CodexAIGCPetersSteenbrinkCh04Sec03Functoriality
import CodexAIGCComparisonMappedRealization
import CodexAIGCPetersSteenbrinkCh05Sec03SimplicialLogHodge
import CodexAIGCNativeGodementTotalDirectImageComparison
import CodexAIGCPetersSteenbrinkCh05Sec03NativeLogFaces
import CodexAIGCPetersSteenbrinkCh05Sec03GeometricFilteredModel
import CodexAIGCDerivedFilteredPushData20261130
import CodexAIGCDerivedFilteredPushQuasiIso20261130
import CodexAIGCResolvedNativeData20261130
import CodexAIGCResolvedNativeAugmentationData20261130
import CodexAIGCResolvedLogFaceCoherence20261130
import CodexAIGCDerivedNativeAugmentationNaturality20261130
import CodexAIGCDerivedNativeFunctoriality20261130

/-!
# Derived beta and resolved native faces

The declaration names and specified maps are retained. Data declarations
are imported from their independent splits. The geometric proof bodies use the actual source and Godement
coherence constructions. Filtered quasi-isomorphism preservation is supplied
by the bounded Godement acyclicity and associated-graded comparisons.
-/

/- Original section: CodexAIGCDerivedFilteredSheafPushforward.lean -/
/-!
# Maps of the existing filtered Godement derived pushforward

Peters--Steenbrink, Appendix B, filtered version of (B-19), p. 418,
and Definition 5.32, p. 125.  The object construction `derivedFilteredPush`
already resolves the original filtered complex before ordinary direct image.
This module supplies its actual maps and functor laws.  The filtration is
the image of f_* Gtot(W_m K), not the canonical truncation of f_* Gtot(K).

Preservation of filtered quasi-isomorphisms for this specified functor
follows from its natural associated-graded comparison, the bounded-below
Godement augmentation, and acyclicity of the resolved terms for f_*.
The input complexes carry the original boundedness assumptions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush

open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open ExactFunctorFiltrations
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)


/-- The specified Godement model preserves filtered quasi-isomorphisms.
Boundedness and degreewise finiteness are part of `BoundedFiltered`; the
proof applies the comparison for its actual original weight filtration. -/
theorem preservesFilteredQuasiIso {C D : BoundedFiltered R S}
    (u : C ⟶ D) (hu : FilteredQuasiIso R S u) :
    FilteredQuasiIso R T ((functor R f).map u) := by
  exact preservesFilteredQuasiIso_proved R f u hu

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush.functor

/- Original section: CodexAIGCPetersSteenbrinkCh05Sec03DerivedBetaComparison.lean -/
/-!
# The original beta diagram after filtered derived pushforward

Sources: Peters--Steenbrink, Proposition--Definition 4.11, p. 98;
Definition 5.32, p. 125; Appendix B, filtered (B-19), p. 418.

This module retains the actual six vertices and five arrows of the existing
`hodgeDeRhamBeta`, including its chosen K-injective open-de-Rham vertex.
The same filtered Godement-derived functor is applied to every vertex and
arrow over the augmentation base.  The five complex-coefficient vertices
are first restricted along the original coefficient map, exactly as in the
old beta diagram; no unproved commutation of scalar restriction and spatial
derived pushforward is used.

The result is an objectwise comparison.  It does not provide a strict
`PseudoMorphism.Hom` for geometric cofaces, identify independently chosen
K-injective lifts strictly, or totalize a semisimplicial mixed Hodge complex.
Filtered quasi-isomorphism preservation is supplied by
`DerivedFilteredPush.preservesFilteredQuasiIso`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CodexAIGC.MixedHodge.NativeSheafCoefficients
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open Comparison

variable (R : Type) [CommRing R] {X : AnalyticManifold}
  (D : SimpleNormalCrossingDivisor X) {Y : TopCat}
  (ε : X.space ⟶ Y) (coeff : R →+* ℂ)

/-- The five original tail vertices, with their original filtrations and
coefficient restriction.  Indices are: complex Godement constants, original
K-injective Rj_* de Rham, punctured de Rham, logarithmic de Rham with tau,
and logarithmic de Rham with W. -/
def betaTailVertex : Fin 5 → BoundedFiltered R X.space
  | 0 => (canonicalFiltered (godementDirectImagePlus ℂ D)).restrictCoefficients coeff
  | 1 => (canonicalFiltered (derivedOpenDeRhamPlus D)).restrictCoefficients coeff
  | 2 => (canonicalFiltered (puncturedPlus D)).restrictCoefficients coeff
  | 3 => (logCanonical D).restrictCoefficients coeff
  | 4 => (logBifiltered D).weightFrontend.restrictCoefficients coeff

/-- Resolve the original filtered vertex before pushing to Y.  In
particular this is not canonical truncation after ordinary pushforward. -/
def derivedBetaTailVertex (i : Fin 5) : BoundedFiltered R Y :=
  derivedFilteredPush R ε (betaTailVertex R D coeff i)

/-- The original constant-to-open-de-Rham comparison, after the specified
filtered derived pushforward.  The original `openGodementLift` is retained. -/
def derivedBetaArrow01 :
    derivedBetaTailVertex R D ε coeff 0 ⟶
      derivedBetaTailVertex R D ε coeff 1 :=
  (DerivedFilteredPush.functor R ε).map
    ((CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.restrictWeightedFunctor coeff).map
      (canonicalFilteredMap (godementToDerivedOpen D)))

/-- The original punctured-to-derived-open comparison. -/
def derivedBetaArrow21 :
    derivedBetaTailVertex R D ε coeff 2 ⟶
      derivedBetaTailVertex R D ε coeff 1 :=
  (DerivedFilteredPush.functor R ε).map
    ((CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.restrictWeightedFunctor coeff).map
      (canonicalFilteredMap (puncturedToDerivedOpen D)))

/-- The original logarithmic inclusion into punctured forms. -/
def derivedBetaArrow32 :
    derivedBetaTailVertex R D ε coeff 3 ⟶
      derivedBetaTailVertex R D ε coeff 2 :=
  (DerivedFilteredPush.functor R ε).map
    ((CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.restrictWeightedFunctor coeff).map
      (canonicalFilteredMap (logToPunctured D)))

/-- The original canonical-to-logarithmic-weight comparison, retaining
the two different filtrations on the same original log de Rham complex. -/
def derivedBetaArrow34 :
    derivedBetaTailVertex R D ε coeff 3 ⟶
      derivedBetaTailVertex R D ε coeff 4 :=
  (DerivedFilteredPush.functor R ε).map
    ((CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.restrictWeightedFunctor coeff).map (tauToWeight D))

theorem derivedBetaArrow01_filteredQuasiIso :
    FilteredQuasiIso R Y (derivedBetaArrow01 R D ε coeff) :=
  DerivedFilteredPush.preservesFilteredQuasiIso R ε _
    (CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.restrictWeightedFunctor_quasiIso coeff _
      (canonicalFilteredMap_quasiIso _ (godementToDerivedOpen_quasiIso D)))

theorem derivedBetaArrow21_filteredQuasiIso :
    FilteredQuasiIso R Y (derivedBetaArrow21 R D ε coeff) :=
  DerivedFilteredPush.preservesFilteredQuasiIso R ε _
    (CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.restrictWeightedFunctor_quasiIso coeff _
      (canonicalFilteredMap_quasiIso _ (puncturedToDerivedOpen_quasiIso D)))

theorem derivedBetaArrow32_filteredQuasiIso :
    FilteredQuasiIso R Y (derivedBetaArrow32 R D ε coeff) :=
  DerivedFilteredPush.preservesFilteredQuasiIso R ε _
    (CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.restrictWeightedFunctor_quasiIso coeff _
      (canonicalFilteredMap_quasiIso _ (proposition_4_3_inclusion D)))

theorem derivedBetaArrow34_filteredQuasiIso :
    FilteredQuasiIso R Y (derivedBetaArrow34 R D ε coeff) :=
  DerivedFilteredPush.preservesFilteredQuasiIso R ε _
    (CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.restrictWeightedFunctor_quasiIso coeff _ (lemma_4_9_1 D))

/-- The actual old beta pseudo-morphism transported by one specified
filtered-derived functor.  The target is the derived pushforward of the
original restricted object, not an asserted scalar-extension comparison.
No quasi-isomorphism claim is imposed on the first coefficient arrow. -/
def derivedBetaComparison :
    PseudoMorphism (fun {_ _} u => FilteredQuasiIso R Y u)
      (derivedFilteredPush R ε (canonicalFiltered (godementDirectImagePlus R D)))
      (derivedFilteredPush R ε
        ((logBifiltered D).weightFrontend.restrictCoefficients coeff)) :=
  (hodgeDeRhamBeta D coeff).map (DerivedFilteredPush.functor R ε)
    (DerivedFilteredPush.preservesFilteredQuasiIso R ε)

/-- The first intermediate vertex is exactly the resolved original one. -/
@[simp] theorem derivedBetaComparison_intermediate :
    (derivedBetaComparison R D ε coeff).intermediate =
      derivedBetaTailVertex R D ε coeff 0 := rfl

/-- The four orientations in the original tail are unchanged. -/
@[simp] theorem derivedBetaComparison_shape :
    (derivedBetaComparison R D ε coeff).shape =
      .forward (.backward (.backward (.forward .nil))) := rfl

/-- The first map is anchored to the original constant coefficient map,
not an arbitrary arrow with the same endpoints. -/
theorem derivedBetaComparison_first_chainMap :
    (derivedBetaComparison R D ε coeff).first.chainMap =
      (godementDerivedPushFunctor R ε).map (godementCoefficient D coeff) := by
  change (godementDerivedPushFunctor R ε).map
      (canonicalCoefficientWeighted D coeff).chainMap = _
  exact congrArg (fun u => (godementDerivedPushFunctor R ε).map u)
    (Classical.choose_spec (exists_canonicalCoefficientWeighted D coeff)).1

/-- Every transported tail arrow is the mapped original arrow.  This
identifies the full diagram and does not assert horizontal naturality. -/
theorem derivedBetaComparison_tail :
    (derivedBetaComparison R D ε coeff).tail =
      .forward (derivedBetaArrow01 R D ε coeff)
        (derivedBetaArrow01_filteredQuasiIso R D ε coeff)
        (.backward (derivedBetaArrow21 R D ε coeff)
          (derivedBetaArrow21_filteredQuasiIso R D ε coeff)
          (.backward (derivedBetaArrow32 R D ε coeff)
            (derivedBetaArrow32_filteredQuasiIso R D ε coeff)
            (.forward (derivedBetaArrow34 R D ε coeff)
              (derivedBetaArrow34_filteredQuasiIso R D ε coeff) (.nil _)))) := rfl

/-- Specialization uses the same rational coefficient ring, divisor and
augmentation as the existing Chapter-V level. -/
def LogPairLevel.derivedBeta {Y : TopCat} (L : LogPairLevel Y) :=
  derivedBetaComparison RationalCoefficients L.compactification.divisor.analytic
    L.augmentation (algebraMap RationalCoefficients ℂ)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.derivedBetaComparison

/- Original section: CodexAIGCPetersSteenbrinkCh05Sec03DerivedNativeFaces.lean -/
/-!
# Actual Godement-derived native faces for Definition 5.32

Peters--Steenbrink, Definition 5.32 (printed p. 125), applies derived
augmentation pushforward to each logarithmic level.  Appendix B, formula
(B--19), realizes this as ordinary pushforward after the total Godement
resolution.  Here the native endpoint at level q is literally
epsilon_q* Gtot(logarithmicDeRham D_q), using the project's existing
godementDerivedPushFunctor, rather than epsilon_q* logarithmicDeRham D_q.

Every coface is fixed by the existing logarithmic pullback, the specified
cross-space total-Godement comparison, and the augmentation equality.
The canonical Godement augmentation connects these objects to the previous
ordinary native levels.  This constructs the resolved native endpoint;
it does not construct the remaining vertices of hodgeDeRhamBeta, a strict
PseudoMorphism.Hom for that original zigzag, filtered quasi-isomorphisms,
or a mixed Hodge complex after semisimplicial totalization.

The source-level logarithmic existence obligations and any unresolved
foundational dependencies remain inherited. The three geometric proofs
below are supplied by the independent coherence modules.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04


end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.GeometricLogFaces.nativeAugmentation

/- Exact selected kernel-axiom inspection. These commands report transitive
   dependencies of the named declarations; they do not assert proof completion.
   This is an inspection harness, not a new mathematical theorem. -/

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush.functor
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush.functor

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush.weightStepIso
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush.weightStepIso

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush.map_weightStep
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush.map_weightStep

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush.preservesFilteredQuasiIso
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush.preservesFilteredQuasiIso

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.derivedBetaComparison
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.derivedBetaComparison

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.derivedBetaComparison_first_chainMap
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.derivedBetaComparison_first_chainMap

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.derivedBetaComparison_tail
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.derivedBetaComparison_tail

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.LogPairLevel.derivedBeta
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.LogPairLevel.derivedBeta

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.ResolvedDirectImage.pullback
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.ResolvedDirectImage.pullback

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.ResolvedDirectImage.pullback_augmentation
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.ResolvedDirectImage.pullback_augmentation

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.LogPairLevel.derivedNative
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.LogPairLevel.derivedNative

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.GeometricLogFaces.derivedNativeFace
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.GeometricLogFaces.derivedNativeFace

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.GeometricLogFaces.derivedNativeFace_id
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.GeometricLogFaces.derivedNativeFace_id

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.GeometricLogFaces.derivedNativeFace_comp
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.GeometricLogFaces.derivedNativeFace_comp

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.GeometricLogFaces.nativeToDerived_naturality
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.GeometricLogFaces.nativeToDerived_naturality

#check CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.GeometricLogFaces.nativeAugmentation
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.GeometricLogFaces.nativeAugmentation
