import CodexAIGCPetersSteenbrinkCh05Sec02Modifications
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Definition 5.23 and Lemma-Definition 5.24: strict transforms

The strict transform is the REDUCED closed subscheme of the genuine
scheme fiber product supported on the Zariski closure of its good-open
part. It is neither an arbitrary commuting square nor a topological
closure in an unrelated analytic space.

The common-domination assertion is stated for integral modifications
of an integral base. Integral sources rule out unrelated extra vertical
components. Its minimality is expressed by actual morphisms over the
base, not an abstract order with no scheme interpretation.
Existence and uniqueness are deferred as requested by the statement phase.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec02

/-- The actual scheme map of the existing ordinary proper modification. -/
abbrev ProperModification.schemeMap {S : CubicalComplexVariety 0}
    (R : ProperModification S) := R.f.map.app (op (∅ : Finset (Fin 0)))

/-- The good-open part of the fiber product used in Definition 5.23.
It consists exactly of points lying over X minus the discriminant. -/
def strictTransformGoodOpen {S : CubicalComplexVariety 0}
    (R : ProperModification S) {Y : AlgebraicGeometry.Scheme}
    (a : Y ⟶ S.diagram.obj (op (∅ : Finset (Fin 0)))) :
    Set (pullback (C := AlgebraicGeometry.Scheme) R.schemeMap a) :=
  (pullback.snd R.schemeMap a) ⁻¹' (a ⁻¹' (R.discriminantLocus)ᶜ)

/-- The actual Zariski-closed support, before giving it the reduced
induced scheme structure. -/
def strictTransformSupport {S : CubicalComplexVariety 0}
    (R : ProperModification S) {Y : AlgebraicGeometry.Scheme}
    (a : Y ⟶ S.diagram.obj (op (∅ : Finset (Fin 0)))) :
    Set (pullback (C := AlgebraicGeometry.Scheme) R.schemeMap a) :=
  closure (strictTransformGoodOpen R a)

/-- Definition 5.23: the reduced closed subvariety with exactly the
specified closure support in Xtilde ×_X Y. -/
structure StrictTransformPresentation {S : CubicalComplexVariety 0}
    (R : ProperModification S) {Y : AlgebraicGeometry.Scheme}
    (a : Y ⟶ S.diagram.obj (op (∅ : Finset (Fin 0)))) where
  scheme : AlgebraicGeometry.Scheme
  reduced : AlgebraicGeometry.IsReduced scheme
  inclusion : scheme ⟶ pullback R.schemeMap a
  closed : AlgebraicGeometry.IsClosedImmersion inclusion
  support : Set.range inclusion = strictTransformSupport R a

/-- The vertical map from the strict transform to Y. -/
def StrictTransformPresentation.projection {S : CubicalComplexVariety 0}
    {R : ProperModification S} {Y : AlgebraicGeometry.Scheme}
    {a : Y ⟶ S.diagram.obj (op (∅ : Finset (Fin 0)))}
    (T : StrictTransformPresentation R a) : T.scheme ⟶ Y :=
  T.inclusion ≫ pullback.snd R.schemeMap a

/-- The horizontal map from the strict transform to Xtilde. -/
def StrictTransformPresentation.toModification {S : CubicalComplexVariety 0}
    {R : ProperModification S} {Y : AlgebraicGeometry.Scheme}
    {a : Y ⟶ S.diagram.obj (op (∅ : Finset (Fin 0)))}
    (T : StrictTransformPresentation R a) :
    T.scheme ⟶ R.source.diagram.obj (op (∅ : Finset (Fin 0))) :=
  T.inclusion ≫ pullback.fst R.schemeMap a

/-- The displayed square in Definition 5.23 commutes as scheme morphisms. -/
theorem StrictTransformPresentation.square_commutes {S : CubicalComplexVariety 0}
    {R : ProperModification S} {Y : AlgebraicGeometry.Scheme}
    {a : Y ⟶ S.diagram.obj (op (∅ : Finset (Fin 0)))}
    (T : StrictTransformPresentation R a) :
    T.toModification ≫ R.schemeMap = T.projection ≫ a := by
  simp only [toModification, projection, Category.assoc, pullback.condition]

/-- Existence of the reduced induced closed subscheme in Definition 5.23. -/
theorem definition_5_23_strictTransform_exists {S : CubicalComplexVariety 0}
    (R : ProperModification S) {Y : AlgebraicGeometry.Scheme}
    (a : Y ⟶ S.diagram.obj (op (∅ : Finset (Fin 0)))) :
    Nonempty (StrictTransformPresentation R a) := by
  sorry

/-- Uniqueness is over the specified fiber product, not merely an
unrelated abstract scheme isomorphism. -/
theorem strictTransform_unique_over_fiberProduct {S : CubicalComplexVariety 0}
    {R : ProperModification S} {Y : AlgebraicGeometry.Scheme}
    {a : Y ⟶ S.diagram.obj (op (∅ : Finset (Fin 0)))}
    (T T' : StrictTransformPresentation R a) :
    ∃! e : T.scheme ≅ T'.scheme, e.hom ≫ T'.inclusion = T.inclusion := by
  sorry

/-- Domination of ordinary modifications means existence of an actual
factorizing scheme morphism over the original base. -/
def ModificationDominates {S : CubicalComplexVariety 0}
    (R Q : ProperModification S) : Prop :=
  ∃ g : R.source.diagram.obj (op (∅ : Finset (Fin 0))) ⟶
      Q.source.diagram.obj (op (∅ : Finset (Fin 0))),
    g ≫ Q.schemeMap = R.schemeMap

/-- Reflexivity of scheme-theoretic domination. -/
theorem modificationDominates_refl {S : CubicalComplexVariety 0}
    (R : ProperModification S) : ModificationDominates R R :=
  ⟨𝟙 _, by simp⟩

/-- Transitivity uses actual composition over the base. -/
theorem modificationDominates_trans {S : CubicalComplexVariety 0}
    {R Q T : ProperModification S}
    (hRQ : ModificationDominates R Q) (hQT : ModificationDominates Q T) :
    ModificationDominates R T := by
  obtain ⟨f,hf⟩ := hRQ
  obtain ⟨g,hg⟩ := hQT
  exact ⟨f ≫ g, by rw [Category.assoc, hg, hf]⟩

/-- Lemma-Definition 5.24 in the integral-variety setting: a finite
family of integral proper modifications has a least common dominator.
All quantifiers refer to the actual proper-modification objects. -/
theorem lemma_definition_5_24_integral
    (S : CubicalComplexVariety 0)
    [AlgebraicGeometry.IsIntegral (S.diagram.obj (op (∅ : Finset (Fin 0))))]
    (n : ℕ) (R : Fin n → ProperModification S)
    (hR : ∀ i, AlgebraicGeometry.IsIntegral
      ((R i).source.diagram.obj (op (∅ : Finset (Fin 0))))) :
    ∃ Q : ProperModification S,
      AlgebraicGeometry.IsIntegral
        (Q.source.diagram.obj (op (∅ : Finset (Fin 0)))) ∧
      (∀ i, ModificationDominates Q (R i)) ∧
      (∀ T : ProperModification S,
        AlgebraicGeometry.IsIntegral
          (T.source.diagram.obj (op (∅ : Finset (Fin 0)))) →
        (∀ i, ModificationDominates T (R i)) → ModificationDominates T Q) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec02
