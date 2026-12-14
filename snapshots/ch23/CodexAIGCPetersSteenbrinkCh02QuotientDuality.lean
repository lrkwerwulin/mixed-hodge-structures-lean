import CodexAIGCPetersSteenbrinkCh02AnalyticDualizing
import CodexAIGCPetersSteenbrinkCh02QuotientForms

/-! Corollaries 2.47 and 2.48. The canonical sheaf and differential
forms are O-modules pushed forward from the actual regular locus. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Ch04
open scoped ZeroObject

/-- The ringed space associated with the actual local finite quotients. -/
def VManifold.asComplexRingedSpace (X : VManifold) : ComplexRingedSpace where
  space := X.space
  structureSheaf := X.holomorphicRingSheaf
  scalar U := algebraMap ℂ (X.holomorphicFunctions U)
  scalar_restriction := by sorry
  local_stalk := by sorry

def VManifold.asPureDimensionalAnalyticSpace (X : VManifold) : PureDimensionalAnalyticSpace where
  toComplexRingedSpace := X.asComplexRingedSpace
  hausdorff := X.hausdorff
  secondCountable := X.secondCountable
  dimension := X.dimension
  local_embedding := by sorry
  dimension_stalk := by sorry

namespace VRegularLocus

variable {X : VManifold} (S : VRegularLocus X)

/-- Restriction of functions from a quotient to its regular locus is
given by evaluation along the actual open inclusion. -/
def ringRestriction :
    X.asComplexRingedSpace.structureSheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat S.inclusion).obj (manifoldRinged S.manifold).structureSheaf :=
  ObjectProperty.homMk {
    app U := CommRingCat.ofHom {
      toFun := fun u => ⟨fun x => u.val ⟨S.inclusion x.val, x.property⟩, by sorry⟩
      map_one' := by sorry
      map_mul' := by sorry
      map_zero' := by sorry
      map_add' := by sorry }
    naturality := by sorry }

/-- The actual sheaf `i_* Ω^p_{Xreg}`, with the O-module structure
given by restriction of functions to the regular locus. -/
def reflexiveModuleForms (p : ℕ) : X.asComplexRingedSpace.Modules :=
  (analyticModulePushforward S.inclusion S.ringRestriction).obj (holomorphicModuleForms S.manifold p)

abbrev canonicalSheaf := S.reflexiveModuleForms X.dimension

/-- Extend the usual form sheaves by zero in the negative degrees. -/
def reflexiveFormsInDegree (p : ℤ) : X.asComplexRingedSpace.Modules :=
  if p < 0 then 0 else S.reflexiveModuleForms p.toNat

theorem reflexiveFormsInDegree_isZero (p : ℤ) (hp : p < 0 ∨ X.dimension < p) :
    IsZero (S.reflexiveFormsInDegree p) := by
  sorry

private def formOnRegular (p : ℕ) (U : Opens X.space)
    (a : (S.reflexiveModuleForms p).val.obj (op U)) :
    HolomorphicForm S.manifold ((Opens.map S.inclusion).obj U) p :=
  (Classical.choice (exists_holomorphicModuleForms S.manifold p)).forms
    ((Opens.map S.inclusion).obj U) a

/-- The map into Hom is the actual exterior product on every regular
open set, with its usual shuffle signs. -/
def IsWedgeDualityMap (p : ℕ) (hp : p ≤ X.dimension)
    (f : S.reflexiveModuleForms (X.dimension-p) ⟶
      X.asComplexRingedSpace.sheafHom (S.reflexiveModuleForms p) S.canonicalSheaf) : Prop :=
  ∀ (U : Opens X.space) (a : (S.reflexiveModuleForms p).val.obj (op U))
    (b : (S.reflexiveModuleForms (X.dimension-p)).val.obj (op U))
    (e : Chart S.manifold) (z : Coordinates S.manifold)
    (_ : z ∈ chartDomain S.manifold ((Opens.map S.inclusion).obj U) e)
    (v : Fin X.dimension → Coordinates S.manifold),
    let L := (f.val.app (op U)) b
    let c := L.val ⟨U, le_rfl⟩ a
    (S.formOnRegular X.dimension U c).val e z v =
      wedgeValue S.manifold p (X.dimension-p) ((S.formOnRegular p U a).val e z)
        ((S.formOnRegular (X.dimension-p) U b).val e z) (fun j => v (Fin.cast (by omega) j))

end VRegularLocus

/-- For a V-manifold the dimension-normalized dualizing complex may
be taken to be the actual pushforward of top forms from the regular locus. -/
theorem vManifold_normalizedDualizing (X : VManifold) (S : VRegularLocus X) :
    ∃ D : AnalyticDualityRealization,
      let Q := (CochainComplex.Plus.quasiIso X.asComplexRingedSpace.Modules).Q
      Nonempty (Q.obj (D.dualizing X.asPureDimensionalAnalyticSpace).normalized ≅
        Q.obj (X.asComplexRingedSpace.singletonModule S.canonicalSheaf)) := by
  sorry

/-- The duality of the form sheaves and the vanishing of higher
sheaf Ext in Corollary 2.47. The Hom comparison is determined by wedge. -/
theorem corollary_2_47 (X : VManifold) (S : VRegularLocus X) (p : ℕ) (hp : p ≤ X.dimension) :
    (∃ e : S.reflexiveModuleForms (X.dimension-p) ≅
        X.asComplexRingedSpace.sheafHom (S.reflexiveModuleForms p) S.canonicalSheaf,
      S.IsWedgeDualityMap p hp e.hom) ∧
    (∀ i : ℤ, 0 < i → IsZero (X.asComplexRingedSpace.analyticLocalExt (S.reflexiveModuleForms p)
      (X.asComplexRingedSpace.singletonModule S.canonicalSheaf) i)) := by
  sorry

/-- Corollary 2.48 on a compact V-manifold. The two indices are
complementary for the same dimension. -/
theorem corollary_2_48 (X : VManifold) [CompactSpace X.space] (S : VRegularLocus X)
    (p : ℕ) (_ : p ≤ X.dimension) (q : ℤ) :
    Nonempty (Module.Dual ℂ (X.asComplexRingedSpace.analyticCohomology (S.reflexiveModuleForms p) q) ≃ₗ[ℂ]
      X.asComplexRingedSpace.analyticCohomology
        (S.reflexiveModuleForms (X.dimension-p)) ((X.dimension : ℤ)-q)) := by
  sorry

/-- The zero-degree convention also covers form degrees outside the
geometric range without truncating n−p to zero as a natural number. -/
theorem corollary_2_47_allDegrees (X : VManifold) (S : VRegularLocus X) (p : ℤ) :
    Nonempty (S.reflexiveFormsInDegree ((X.dimension : ℤ)-p) ≅
      X.asComplexRingedSpace.sheafHom (S.reflexiveFormsInDegree p) S.canonicalSheaf) ∧
    ∀ i : ℤ, 0 < i → IsZero (X.asComplexRingedSpace.analyticLocalExt (S.reflexiveFormsInDegree p)
      (X.asComplexRingedSpace.singletonModule S.canonicalSheaf) i) := by
  sorry

theorem corollary_2_48_allDegrees (X : VManifold) [CompactSpace X.space] (S : VRegularLocus X) (p q : ℤ) :
    Nonempty (Module.Dual ℂ (X.asComplexRingedSpace.analyticCohomology (S.reflexiveFormsInDegree p) q) ≃ₗ[ℂ]
      X.asComplexRingedSpace.analyticCohomology (S.reflexiveFormsInDegree ((X.dimension : ℤ)-p))
        ((X.dimension : ℤ)-q)) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
