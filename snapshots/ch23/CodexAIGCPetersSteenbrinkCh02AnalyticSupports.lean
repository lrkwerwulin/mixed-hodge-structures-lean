import CodexAIGCPetersSteenbrinkCh02StructureSheaf
import CodexAIGCPetersSteenbrinkCh02AlmostKahler
import CodexAIGCPetersSteenbrinkCh02LocalCohomology
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Topology.Sheaves.Stalks

/-! The analytic supports in Lemma 2.39 and Corollary 2.40. Codimension
is computed from the actual holomorphic germ algebra of the reduced support. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open NativeModuleSheaves Ch04

/-- A closed reduced analytic support in the ambient manifold. -/
structure ClosedAnalyticSupport (X : AnalyticManifold) where
  carrier : Set X.space
  analytic : (manifoldAsVManifold X).IsAnalyticSubset carrier

namespace ClosedAnalyticSupport

variable {X : AnalyticManifold} (Z : ClosedAnalyticSupport X)

def complement : Opens X.space := ⟨Z.carrierᶜ, Z.analytic.1.isOpen_compl⟩

private abbrev analyticGermRing (x : X.space) :=
  ((manifoldAsVManifold X).holomorphicRingPresheaf).stalk x

/-- The ideal of germs represented by holomorphic functions vanishing
on the support near x. -/
def vanishingIdeal (x : X.space) : Ideal (analyticGermRing x) :=
  let A := manifoldAsVManifold X
  Ideal.span {g | ∃ (U : Opens X.space) (hx : x ∈ U) (u : A.holomorphicFunctions U),
    (∀ y : U, y.val ∈ Z.carrier → u.val y = 0) ∧
      (A.holomorphicRingPresheaf.germ U x hx).hom u = g}

/-- Pure codimension c means the reduced holomorphic germ ring has
dimension dim X−c at each point of the support. -/
def HasPureCodimension (c : ℕ) : Prop :=
  c ≤ X.dimension ∧ ∀ x ∈ Z.carrier,
    ringKrullDim ((analyticGermRing x) ⧸ Z.vanishingIdeal x) = ↑(X.dimension-c)

end ClosedAnalyticSupport

private def holomorphicModulePresheaf (X : AnalyticManifold) :
    TopCat.Presheaf (ModuleCat ℂ) X.space where
  obj U := ModuleCat.of ℂ ((manifoldAsVManifold X).holomorphicFunctions U.unop)
  map f := ModuleCat.ofHom ((manifoldAsVManifold X).restrictHolomorphic (leOfHom f.unop)).toLinearMap
  map_id := by intro U; ext f x; rfl
  map_comp := by intro U V W f g; ext a x; rfl

private def holomorphicModuleSheaf (X : AnalyticManifold) : ModuleSheaf ℂ X.space :=
  ⟨holomorphicModulePresheaf X, by sorry⟩

private def restrictToOpen (X : AnalyticManifold) (U : Opens X.space) :
    ModuleSheaf ℂ X.space ⥤ ModuleSheaf ℂ (TopCat.of U) :=
  TopCat.Sheaf.pullback (ModuleCat ℂ) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

/-- Local triviality on the underlying complex module sheaf, as follows
from local freeness over O_X. This is enough for the support calculation. -/
def LocallyFreeHolomorphicUnderlying (X : AnalyticManifold) (E : ModuleSheaf ℂ X.space) : Prop :=
  ∀ x : X.space, ∃ U : Opens X.space, x ∈ U ∧ ∃ r : ℕ,
    Nonempty ((restrictToOpen X U).obj E ≅
      Limits.piObj (fun _ : Fin r => (restrictToOpen X U).obj (holomorphicModuleSheaf X)))

/-- Lemma 2.39(1), on the actual local cohomology sheaves. -/
theorem lemma_2_39_vanishing {X : AnalyticManifold} (Z : ClosedAnalyticSupport X)
    (c : ℕ) (hZ : Z.HasPureCodimension c) (E : ModuleSheaf ℂ X.space)
    (hE : LocallyFreeHolomorphicUnderlying X E) (q : ℕ) (hq : q < c) :
    IsZero ((localCohomologySheaf ℂ X.space Z.complement q).obj E) := by
  sorry

/-- Lemma 2.39(2), the lowest-degree identification. -/
theorem lemma_2_39_lowestDegree {X : AnalyticManifold} (Z : ClosedAnalyticSupport X)
    (c : ℕ) (hZ : Z.HasPureCodimension c) (E : ModuleSheaf ℂ X.space)
    (hE : LocallyFreeHolomorphicUnderlying X E) :
    Nonempty (supportedTermCohomology ℂ X.space Z.complement E 0 (c : ℤ) ≅
      (nativeGlobalSections ℂ X.space).obj ((localCohomologySheaf ℂ X.space Z.complement c).obj E)) :=
  localCohomologyLowestDegree ℂ X.space Z.complement E c
    (fun q hq => lemma_2_39_vanishing Z c hZ E hE q hq)

/-- The row of (II–13) below the codimension vanishes, giving the
geometrical hypothesis of the corrected Corollary 2.40. -/
theorem analyticSupportTermCohomology_vanishing {X : AnalyticManifold}
    (Z : ClosedAnalyticSupport X) (c : ℕ) (hZ : Z.HasPureCodimension c)
    (E : ModuleSheaf ℂ X.space) (hE : LocallyFreeHolomorphicUnderlying X E)
    (r q : ℤ) (hq : q < (c : ℤ)) :
    IsZero (supportedTermCohomology ℂ X.space Z.complement E r q) := by
  sorry

/-- Corrected Corollary 2.40 on analytic supports and locally free terms. -/
theorem corollary_2_40_analytic {X : AnalyticManifold} (Z : ClosedAnalyticSupport X)
    (c : ℕ) (hZ : Z.HasPureCodimension c) (s : ℤ)
    (K : CochainComplex.Plus (ModuleSheaf ℂ X.space))
    (hK : ∀ r : ℤ, s ≤ r → LocallyFreeHolomorphicUnderlying X (K.obj.X r)) :
    (∀ m : ℤ, m < s+c → IsZero ((supportedHypercohomology ℂ X.space Z.complement m).obj
      (supportedTruncation ℂ X.space K s))) ∧
    ∃ e : (supportedHypercohomology ℂ X.space Z.complement ((c : ℤ)+s)).obj
        (supportedTruncation ℂ X.space K s) ≅
        kernel (supportedTermDifferential ℂ X.space Z.complement K s c),
      e.hom ≫ kernel.ι _ = (supportedHypercohomology ℂ X.space Z.complement ((c : ℤ)+s)).map
        (supportedTruncationProjection ℂ X.space K s) :=
  corollary_2_40_of_term_vanishing ℂ X.space Z.complement K s c
    (fun r q hr hq => analyticSupportTermCohomology_vanishing Z c hZ (K.obj.X r) (hK r hr) r q hq)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
