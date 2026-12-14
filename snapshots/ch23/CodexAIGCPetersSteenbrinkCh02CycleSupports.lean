import CodexAIGCPetersSteenbrinkCh02SupportMaps
import CodexAIGCPetersSteenbrinkCh02AnalyticSupports
import CodexAIGCPetersSteenbrinkCh02DeRhamFiltration

/-! The direct sum and the weighted sum of refined classes for a cycle
in Remark 2.41, with the actual inclusions of supports. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped DirectSum

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory Ch04

variable {X : AnalyticManifold}

/-- Irreducible among closed analytic subsets of the ambient manifold. -/
def ClosedAnalyticSupport.IsAnalyticallyIrreducible (Z : ClosedAnalyticSupport X) : Prop :=
  Z.carrier.Nonempty ∧ ∀ A B : ClosedAnalyticSupport X,
    A.carrier ∪ B.carrier = Z.carrier → A.carrier = Z.carrier ∨ B.carrier = Z.carrier

abbrev RefinedSupportCohomology (Z : ClosedAnalyticSupport X) (d : ℕ) :=
  (supportedHypercohomology ℂ X.space Z.complement (2*(d : ℤ))).obj
    (supportedTruncation ℂ X.space (holomorphicDeRhamPlus X) d)

private def supportInclusion {Z W : ClosedAnalyticSupport X} (h : Z.carrier ⊆ W.carrier) (d : ℕ) :
    RefinedSupportCohomology Z d ⟶ RefinedSupportCohomology W d :=
  enlargeSupports ℂ X.space
    (show W.complement ≤ Z.complement from Set.compl_subset_compl.mpr h)
    (supportedTruncation ℂ X.space (holomorphicDeRhamPlus X) d) (2*(d : ℤ))

variable {ι : Type} [Fintype ι] (Z : ι → ClosedAnalyticSupport X)
    (W : ClosedAnalyticSupport X) (hW : W.carrier = ⋃ i, (Z i).carrier)

include hW in
private theorem component_subset (i : ι) : (Z i).carrier ⊆ W.carrier := by
  rw [hW]
  exact Set.subset_iUnion (fun i => (Z i).carrier) i

/-- The canonical arrow from the direct sum of the supported summands
to cohomology with support on their union. -/
def cycleSupportComparison (d : ℕ) :
    (⨁ i, RefinedSupportCohomology (Z i) d) →ₗ[ℂ] RefinedSupportCohomology W d := by
  classical
  exact DirectSum.toModule ℂ ι _ (fun i => (supportInclusion (component_subset Z W hW i) d).hom)

/-- Remark 2.41. Distinct irreducible components of the same codimension
give the indicated direct sum in the critical degree. -/
theorem remark_2_41_directSum (d : ℕ)
    (hc : ∀ i, (Z i).HasPureCodimension d) (hi : ∀ i, (Z i).IsAnalyticallyIrreducible)
    (hd : Function.Injective (fun i => (Z i).carrier)) :
    Function.Bijective (cycleSupportComparison Z W hW d) := by
  sorry

/-- The refined cycle class in the union is the multiplicity-weighted
sum of the component classes after their actual maps of supports. -/
def refinedCycleClass (d : ℕ) (multiplicity : ι → ℤ)
    (τ : ∀ i, RefinedSupportCohomology (Z i) d) : RefinedSupportCohomology W d :=
  ∑ i, multiplicity i • (supportInclusion (component_subset Z W hW i) d) (τ i)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
