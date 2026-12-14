import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Maps.Basic

/-! Local quotient charts and the associated holomorphic functions at
the start of §2.5. Compatibility is agreement of holomorphic functions
on every open subset of the intersection of two charts. -/

noncomputable section

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open TopologicalSpace Topology
attribute [local instance] Classical.propDecidable

abbrev QuotientCoordinates (n : ℕ) := Fin n → ℂ

/-- A chart U/G over an open set in X. Its projection gives the quotient
topology and its fibers are exactly the orbits of the finite action. -/
structure FiniteHolomorphicQuotientChart (X : TopCat) (n : ℕ) where
  domain : Opens (QuotientCoordinates n)
  image : Opens X
  group : Type
  [groupStructure : Group group]
  finite : Finite group
  action : group →* Equiv.Perm domain
  action_holomorphic : ∀ g : group,
    AnalyticOnNhd ℂ (fun z : QuotientCoordinates n =>
      if hz : z ∈ domain then (action g ⟨z, hz⟩ : QuotientCoordinates n) else 0) domain
  projection : C(domain, image)
  quotient_topology : IsQuotientMap projection
  fibers : ∀ a b : domain, projection a = projection b ↔ ∃ g : group, action g a = b

namespace FiniteHolomorphicQuotientChart

variable {X : TopCat} {n : ℕ}

/-- Pullback domain in the ambient coordinates. A function on V is
holomorphic on this chart when its pullback is holomorphic here. -/
def pullbackDomain (C : FiniteHolomorphicQuotientChart X n) (V : Opens X) :
    Set (QuotientCoordinates n) :=
  {z | ∃ hz : z ∈ C.domain, (C.projection ⟨z,hz⟩ : X) ∈ V}

def IsHolomorphic (C : FiniteHolomorphicQuotientChart X n) (V : Opens X) (u : V → ℂ) : Prop :=
  AnalyticOnNhd ℂ (fun z : QuotientCoordinates n =>
    if hz : z ∈ C.domain then
      if hv : (C.projection ⟨z,hz⟩ : X) ∈ V then u ⟨C.projection ⟨z,hz⟩, hv⟩ else 0
    else 0) (C.pullbackDomain V)

end FiniteHolomorphicQuotientChart

/-- The quotient-chart definition of a complex V-manifold in §2.5. -/
structure VManifold where
  space : TopCat
  dimension : ℕ
  hausdorff : T2Space space
  secondCountable : SecondCountableTopology space
  atlas : Set (FiniteHolomorphicQuotientChart space dimension)
  covers : ∀ x : space, ∃ C ∈ atlas, x ∈ C.image
  compatible : ∀ C D, C ∈ atlas → D ∈ atlas → ∀ (V : Opens space),
    V ≤ C.image → V ≤ D.image → ∀ u : V → ℂ,
      C.IsHolomorphic V u ↔ D.IsHolomorphic V u

/-- Holomorphic functions on an open subset of a V-manifold. -/
def VManifold.IsHolomorphic (X : VManifold) (V : Opens X.space) (u : V → ℂ) : Prop :=
  ∀ C ∈ X.atlas, C.IsHolomorphic V u

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
