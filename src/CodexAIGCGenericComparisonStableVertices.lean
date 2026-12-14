import CodexAIGCComparisonLocalNaturality
import CodexAIGCGenericStablePageFunctor

noncomputable section
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open Comparison
variable {K : Type} [Field K]

def StableAt (r : ℕ) (a n : ℤ) (C : BoundedWeightedCochain K) : Prop :=
  C.weighted.spectralCycles r a n=C.weighted.stableCycles a n ∧
    C.weighted.spectralBoundaries r a n=C.weighted.stableBoundaries a n

theorem chain_eventually_all_stable {s : Shape} {C D : BoundedWeightedCochain K}
    (c : Chain (filteredQuasiIso (K:=K)) s C D) (a n : ℤ) :
    ∃ N : ℕ, ∀ r : ℕ,N ≤ r → c.AllObjects (StableAt r a n) := by
  induction c with
  | nil X => exact X.weighted.eventually_stable a n
  | @forward s X M Y f hf tail ih =>
    obtain ⟨N,hN⟩ := X.weighted.eventually_stable a n
    obtain ⟨T,hT⟩ := ih
    refine ⟨max N T,?_⟩
    intro r hr
    exact ⟨hN r (le_trans (le_max_left N T) hr),hT r (le_trans (le_max_right N T) hr)⟩
  | @backward s X M Y f hf tail ih =>
    obtain ⟨N,hN⟩ := X.weighted.eventually_stable a n
    obtain ⟨T,hT⟩ := ih
    refine ⟨max N T,?_⟩
    intro r hr
    exact ⟨hN r (le_trans (le_max_left N T) hr),hT r (le_trans (le_max_right N T) hr)⟩

theorem pseudo_eventually_all_stable {C D : BoundedWeightedCochain K}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C D) (a n : ℤ) :
    ∃ N : ℕ, ∀ r : ℕ,N ≤ r → StableAt r a n C ∧ b.tail.AllObjects (StableAt r a n) := by
  obtain ⟨N,hN⟩ := C.weighted.eventually_stable a n
  obtain ⟨T,hT⟩ := chain_eventually_all_stable b.tail a n
  refine ⟨max N T,?_⟩
  intro r hr
  exact ⟨hN r (le_trans (le_max_left N T) hr),hT r (le_trans (le_max_right N T) hr)⟩

end CodexAIGC.MixedHodge.BoundedWeightedCochain