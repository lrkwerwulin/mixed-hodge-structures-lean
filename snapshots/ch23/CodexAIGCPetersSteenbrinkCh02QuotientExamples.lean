import CodexAIGCPetersSteenbrinkCh02AlmostKahler
import CodexAIGCPetersSteenbrinkCh02WeightedProjective
import CodexAIGCPetersSteenbrinkCh04HolomorphicMaps
import Mathlib.Topology.Algebra.Group.Quotient

/-! Actual finite orbit quotients, Kummer quotients, and the
quasi-smooth subvariety clause of Example 2.42. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Pointwise

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory TopologicalSpace Topology Ch04

/-- The actual orbit relation for a given action by permutations. -/
def finiteOrbit {G T : Type} [Group G] (a : G →* Equiv.Perm T) : Setoid T where
  r x y := ∃ g : G, a g x = y
  iseqv := ⟨fun x => ⟨1, by simp⟩, by
    rintro x y ⟨g, rfl⟩
    exact ⟨g⁻¹, by rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl⟩, by
    rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
    exact ⟨h*g, by rw [map_mul, Equiv.Perm.mul_apply]⟩⟩

structure FiniteHolomorphicAction (G : Type) [Group G] (M : AnalyticManifold) where
  action : G →* Equiv.Perm M.space
  continuous : ∀ g, Continuous (action g)
  holomorphic : ∀ g,
    IsHolomorphicMap M M (TopCat.ofHom ⟨action g, continuous g⟩)

/-- The finite analytic quotient has the actual orbit topology, with
its original projection as a holomorphic map. -/
theorem example_2_42_finiteQuotient {G : Type} [Group G] [Finite G]
    {M : AnalyticManifold} (A : FiniteHolomorphicAction G M) :
    ∃ (X : VManifold) (e : Quotient (finiteOrbit A.action) ≃ₜ X.space),
      X.dimension = M.dimension ∧
        (manifoldAsVManifold M).IsHolomorphicOn X ⊤
          (fun x : (⊤ : Opens M.space) => e (Quotient.mk _ x.val)) := by
  sorry

/-- The Kummer relation on the actual additive quotient by the lattice. -/
def kummerRelation (T : Type) [AddGroup T] : Setoid T where
  r x y := y=x ∨ y= -x
  iseqv := ⟨fun x => Or.inl rfl, by
    intro x y h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (neg_neg _).symm, by
    intro x y z h j
    rcases h with rfl | rfl
    · exact j
    · rcases j with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)⟩

abbrev complexTorus (n : ℕ) (Λ : AddSubgroup (Fin n → ℂ)) := (Fin n → ℂ) ⧸ Λ

abbrev kummerQuotient (n : ℕ) (Λ : AddSubgroup (Fin n → ℂ)) :=
  Quotient (kummerRelation (complexTorus n Λ))

/-- Complex tori use a discrete cocompact lattice. The Kummer space
is the quotient of that torus by the actual inversion. -/
theorem example_2_42_kummer (n : ℕ) (Λ : AddSubgroup (Fin n → ℂ))
    [DiscreteTopology Λ] [CompactSpace (complexTorus n Λ)] :
    ∃ X : VManifold, X.dimension = n ∧ CompactSpace X.space ∧
      Nonempty (kummerQuotient n Λ ≃ₜ X.space) := by
  sorry

/-- A smooth realization of the genuine preimage of the subvariety
under the weighted orbit projection, holomorphically embedded in the
punctured affine space via the given coordinate chart. -/
structure QuasiSmoothCone {n : ℕ} {w : Fin (n+1) → ℕ} (Z : Set (weightedQuotient _ w)) where
  ambient : AnalyticManifold
  ambient_dimension : ambient.dimension = n+1
  ambient_coordinates : ambient.space ≃ₜ PuncturedCoordinates (Fin (n+1))
  ambient_chart : Chart ambient
  ambient_chart_all : ambient_chart.val.source = Set.univ
  ambient_chart_eq : ∀ x i, ambient_chart.val x i =
    (ambient_coordinates x).val (Fin.cast ambient_dimension i)
  cone : AnalyticManifold
  embedding : cone.space ⟶ ambient.space
  holomorphic : IsHolomorphicMap cone ambient embedding
  injective_tangent : ∀ x : cone.space, ∃ e : Chart cone,
    x ∈ e.val.source ∧ Function.Injective (fderiv ℂ
      (fun z => ambient_chart.val (embedding (e.val.symm z))) (e.val x))
  closed : IsClosedEmbedding embedding.hom
  image : ∀ x : ambient.space, x ∈ Set.range embedding ↔ Quotient.mk _ (ambient_coordinates x) ∈ Z

/-- A quasi-smooth projective subvariety is a V-manifold. Smoothness
is imposed on the punctured cone, so the vertex is outside the test. -/
theorem example_2_42_quasiSmooth {n : ℕ} {w : Fin (n+1) → ℕ} (hw : ∀ i, 0 < w i)
    {Z : Set (weightedQuotient _ w)} (C : QuasiSmoothCone Z) (hc : 0 < C.cone.dimension) :
    ∃ X : VManifold, X.dimension = C.cone.dimension-1 ∧ Nonempty (X.space ≃ₜ Z) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
