import CodexAIGCPetersSteenbrinkCh02QuotientCharts
import CodexAIGCAnalyticKahlerForm
import CodexAIGCPureHodge
import Mathlib.Algebra.Group.PUnit
import Mathlib.Topology.Maps.Proper.Basic

/-! Proper analytic modifications and Theorem 2.43 for compact
almost Kähler V-manifolds. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open TopologicalSpace Ch04

/-- The chart of an ordinary manifold is the quotient by the trivial group. -/
def manifoldQuotientChart {Y : AnalyticManifold} (e : Chart Y) :
    FiniteHolomorphicQuotientChart Y.space Y.dimension where
  domain := ⟨e.val.target, e.val.open_target⟩
  image := ⟨e.val.source, e.val.open_source⟩
  group := PUnit
  groupStructure := inferInstance
  finite := inferInstance
  action := 1
  action_holomorphic := by sorry
  projection := ⟨e.val.symm.toHomeomorphSourceTarget, e.val.symm.toHomeomorphSourceTarget.continuous⟩
  quotient_topology := e.val.symm.toHomeomorphSourceTarget.isQuotientMap
  fibers := by sorry

def manifoldAsVManifold (Y : AnalyticManifold) : VManifold where
  space := Y.space
  dimension := Y.dimension
  hausdorff := Y.hausdorff
  secondCountable := Y.secondCountable
  atlas := Set.range (manifoldQuotientChart (Y := Y))
  covers x := by
    obtain ⟨e, he, hx⟩ := Y.covers x
    exact ⟨manifoldQuotientChart ⟨e, he⟩, ⟨⟨e, he⟩, rfl⟩, hx⟩
  compatible := by sorry

namespace VManifold

/-- Pullback of every local holomorphic function is holomorphic on every
open set on which the composition is defined. -/
def IsHolomorphicOn (A B : VManifold) (U : Opens A.space) (f : U → B.space) : Prop :=
  ∀ (W : Opens A.space) (hWU : W ≤ U) (V : Opens B.space)
      (hf : ∀ w : W, f ⟨w, hWU w.property⟩ ∈ V) (u : V → ℂ),
    B.IsHolomorphic V u → A.IsHolomorphic W (fun w => u ⟨f ⟨w, hWU w.property⟩, hf w⟩)

/-- A closed analytic subset has local defining holomorphic functions. -/
def IsAnalyticSubset (X : VManifold) (Z : Set X.space) : Prop :=
  IsClosed Z ∧ ∀ x : X.space, ∃ U : Opens X.space, x ∈ U ∧
    ∃ (n : ℕ) (u : Fin n → U → ℂ),
      (∀ i, X.IsHolomorphic U (u i)) ∧ (∀ y : U, y.val ∈ Z ↔ ∀ i, u i y = 0)

end VManifold

/-- A proper modification is a surjective proper holomorphic map whose
restriction off a closed nowhere dense analytic subset is biholomorphic. -/
structure VProperModification (A B : VManifold) where
  map : C(A.space, B.space)
  holomorphic : A.IsHolomorphicOn B ⊤ (fun x : (⊤ : Opens A.space) => map x)
  proper : IsProperMap map
  surjective : Function.Surjective map
  exceptional : Set B.space
  exceptional_analytic : B.IsAnalyticSubset exceptional
  exceptional_nowhereDense : IsNowhereDense exceptional
  targetOpen : Opens B.space
  targetOpen_eq : (targetOpen : Set B.space) = exceptionalᶜ
  sourceOpen : Opens A.space
  sourceOpen_eq : (sourceOpen : Set A.space) = map ⁻¹' targetOpen
  iso : sourceOpen ≃ₜ targetOpen
  iso_agrees : ∀ x : sourceOpen, (iso x : B.space) = map x
  inverse_holomorphic : B.IsHolomorphicOn A targetOpen (fun y => iso.symm y)

/-- Bimeromorphism as a common proper modification of the two manifolds. -/
def BimeromorphicManifolds (X Y : AnalyticManifold) : Prop :=
  ∃ Z : AnalyticManifold,
    Nonempty (VProperModification (manifoldAsVManifold Z) (manifoldAsVManifold X)) ∧
    Nonempty (VProperModification (manifoldAsVManifold Z) (manifoldAsVManifold Y))

/-- The almost Kähler condition from §2.5. -/
structure AlmostKahlerVManifold (X : VManifold) where
  resolution : AnalyticManifold
  kahlerModel : AnalyticManifold
  kahler : KahlerForm kahlerModel
  bimeromorphic : BimeromorphicManifolds resolution kahlerModel
  modification : VProperModification (manifoldAsVManifold resolution) X

/-- Theorem 2.43 with compactness made explicit. The output is a pure
Hodge structure on the actual rational constant-sheaf cohomology. -/
theorem theorem_2_43 (X : VManifold) [CompactSpace X.space]
    (_ : AlmostKahlerVManifold X) (k : ℤ) :
    ∃ h : Module.Finite ℚ (ordinaryCohomology ℚ X.space k),
      letI := h
      Nonempty (PureHodgeStructure (ordinaryCohomology ℚ X.space k) k) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
