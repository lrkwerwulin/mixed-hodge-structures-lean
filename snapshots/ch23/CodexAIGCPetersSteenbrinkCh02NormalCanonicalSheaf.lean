import CodexAIGCPetersSteenbrinkCh02AnalyticDualizing
import CodexAIGCPetersSteenbrinkCh02CohenMacaulay
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! The canonical sheaf on a normal Cohen–Macaulay analytic space
in §2.5.2 is the actual direct image of top forms on its regular locus. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory Opposite TopologicalSpace Topology Ch04

abbrev ComplexRingedSpace.holomorphicStalk (X : ComplexRingedSpace) (x : X.space) :=
  TopCat.Presheaf.stalk (C := CommRingCat) (X := X.space) X.structureSheaf.obj x

def IsNormalCohenMacaulay (X : PureDimensionalAnalyticSpace) : Prop :=
  ∀ x : X.space,
    IsDomain (X.toComplexRingedSpace.holomorphicStalk x) ∧
    IsIntegrallyClosed (X.toComplexRingedSpace.holomorphicStalk x) ∧
    IsCohenMacaulayLocalRing (X.toComplexRingedSpace.holomorphicStalk x)

/-- The smooth locus has exactly the regular stalks. The analytic
manifold's sheaf identifies with the restriction of the original sheaf
on every open contained in this locus. -/
structure AnalyticRegularLocus (X : PureDimensionalAnalyticSpace) where
  manifold : AnalyticManifold
  inclusion : manifold.space ⟶ X.space
  openEmbedding : IsOpenEmbedding inclusion.hom
  dimension : manifold.dimension = X.dimension
  range_regular : Set.range inclusion =
    {x | IsRegularLocalRing (X.toComplexRingedSpace.holomorphicStalk x)}
  structureMap : X.structureSheaf ⟶
    (TopCat.Sheaf.pushforward CommRingCat inclusion).obj (manifoldRinged manifold).structureSheaf
  scalar_compatible : ∀ U : Opens X.space,
    (structureMap.hom.app (op U)).hom.comp (X.scalar U) =
      (manifoldRinged manifold).scalar ((Opens.map inclusion).obj U)
  restriction_isIso : ∀ U : Opens X.space, (U : Set X.space) ⊆ Set.range inclusion →
    IsIso (structureMap.hom.app (op U))

theorem exists_analyticRegularLocus (X : PureDimensionalAnalyticSpace) :
    Nonempty (AnalyticRegularLocus X) := by
  sorry

def AnalyticRegularLocus.canonicalSheaf {X : PureDimensionalAnalyticSpace} (S : AnalyticRegularLocus X) :
    X.toComplexRingedSpace.Modules :=
  (analyticModulePushforward S.inclusion S.structureMap).obj
    (holomorphicModuleForms S.manifold X.dimension)

/-- The duality realization can be chosen simultaneously with the
canonical normalization `i_*Ωⁿ` in degree zero on every normal
Cohen–Macaulay space. Local calibration alone would allow a line-bundle
twist, so this is a condition on the simultaneous global choice. -/
theorem normalCohenMacaulay_canonicalSheaf :
    ∃ D : AnalyticDualityRealization,
      ∀ (X : PureDimensionalAnalyticSpace), IsNormalCohenMacaulay X →
        ∀ S : AnalyticRegularLocus X,
          let Q := (CochainComplex.Plus.quasiIso X.toComplexRingedSpace.Modules).Q
          Nonempty (Q.obj (D.dualizing X).normalized ≅
            Q.obj (X.toComplexRingedSpace.singletonModule S.canonicalSheaf)) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
