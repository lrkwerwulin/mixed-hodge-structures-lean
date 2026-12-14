import CodexAIGCZeroPageStability
import CodexAIGCRationalHodgeE0
import CodexAIGCPureWeightVanishing

/-! The full weight induction for normalized rational mixed Hodge complexes.
The Deligne finite-page filtration criterion is an explicit input to this
intermediate module, to be supplied by the scalar-extension comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open Complexification
namespace FilteredRationalCochainComplex

def PagePurity (C : FilteredRationalCochainComplex.{u}) (r : ℕ) : Prop :=
  ∀ a n : ℤ, FiniteDimensional ℚ (C.SpectralPage r a n) ∧
    IsPure (a+n) (C.pageInductiveHodge r a n)

def PageStrictness (C : FilteredRationalCochainComplex.{u}) (r : ℕ) : Prop :=
  ∀ a n p : ℤ, FilteredLinearMap.Strict ((C.spectralDifferential r a n).baseChange ℂ)
    ((C.pageInductiveHodge r a n).step p)
    ((C.pageInductiveHodge r (a-(r:ℤ)) (n+1)).step p)

def PageFiltrationComparison (C : FilteredRationalCochainComplex.{u}) (r : ℕ) : Prop :=
  ∀ a n p : ℤ, (C.pageDirectHodge r a n).step p=(C.pageInductiveHodge r a n).step p

def HasDelignePageCriterion (C : FilteredRationalCochainComplex.{u}) : Prop :=
  ∀ r : ℕ, (∀ s : ℕ, s < r → C.PageStrictness s) → C.PageFiltrationComparison r

def PageZeroDifferentials (C : FilteredRationalCochainComplex.{u}) (r : ℕ) : Prop :=
  ∀ a n : ℤ, C.spectralDifferential r a n=0 ∧ C.spectralIncoming r a n=0

theorem pageZeroDifferentials_of_purity (C : FilteredRationalCochainComplex.{u})
    (r : ℕ) (hr : 2 ≤ r) (hpure : C.PagePurity r)
    (hcomp : C.PageFiltrationComparison r) : C.PageZeroDifferentials r := by
  intro a n
  letI := (hpure a n).1
  letI := (hpure (a-(r:ℤ)) (n+1)).1
  letI := (hpure (a+(r:ℤ)) (n-1)).1
  let A : PureHodgeStructure (C.SpectralPage r a n) (a+n) :=
    ⟨C.pageInductiveHodge r a n,(hpure a n).2⟩
  let B : PureHodgeStructure (C.SpectralPage r (a-(r:ℤ)) (n+1)) (a-(r:ℤ)+(n+1)) :=
    ⟨C.pageInductiveHodge r (a-(r:ℤ)) (n+1),(hpure (a-(r:ℤ)) (n+1)).2⟩
  let P : PureHodgeStructure (C.SpectralPage r (a+(r:ℤ)) (n-1)) (a+(r:ℤ)+(n-1)) :=
    ⟨C.pageInductiveHodge r (a+(r:ℤ)) (n-1),(hpure (a+(r:ℤ)) (n-1)).2⟩
  constructor
  · apply higherWeight_preserving_map_eq_zero A B (C.spectralDifferential r a n)
    · intro p
      change ((C.pageInductiveHodge r a n).step p).map _ ≤
        (C.pageInductiveHodge r (a-(r:ℤ)) (n+1)).step p
      rw [← hcomp a n p,← hcomp (a-(r:ℤ)) (n+1) p]
      exact C.spectralDifferential_preserves_directHodge r a n p
    · omega
  · apply higherWeight_preserving_map_eq_zero P A (C.spectralIncoming r a n)
    · intro p
      change ((C.pageInductiveHodge r (a+(r:ℤ)) (n-1)).step p).map _ ≤
        (C.pageInductiveHodge r a n).step p
      rw [← hcomp (a+(r:ℤ)) (n-1) p,← hcomp a n p]
      exact C.spectralIncoming_preserves_directHodge r a n p
    · omega

theorem pageStrictness_of_zero (C : FilteredRationalCochainComplex.{u}) (r : ℕ)
    (hzero : C.PageZeroDifferentials r) : C.PageStrictness r := by
  intro a n p
  rw [(hzero a n).1,LinearMap.baseChange_zero]
  simp [FilteredLinearMap.Strict]

theorem pagePurity_succ_of_zero (C : FilteredRationalCochainComplex.{u}) (r : ℕ)
    (hpure : C.PagePurity r) (hzero : C.PageZeroDifferentials r) : C.PagePurity (r+1) := by
  intro a n
  letI := (hpure a n).1
  let e := C.zeroNextPageEquiv r a n (hzero a n).1 (hzero a n).2
  letI : FiniteDimensional ℚ (C.SpectralPage (r+1) a n) := e.symm.finiteDimensional
  refine ⟨inferInstance,?_⟩
  let A : PureHodgeStructure (C.SpectralPage r a n) (a+n) :=
    ⟨C.pageInductiveHodge r a n,(hpure a n).2⟩
  intro p
  rw [C.pageInductiveHodge_succ_of_zero r a n p (hzero a n).1 (hzero a n).2,
    C.pageInductiveHodge_succ_of_zero r a n (a+n-p+1) (hzero a n).1 (hzero a n).2]
  exact (A.transport e).opposed p

end FilteredRationalCochainComplex

namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

theorem eTwo_pagePurity : H.filtered.PagePurity 2 := by
  intro a n
  refine ⟨inferInstance,?_⟩
  intro p
  rw [← H.eTwoPure_hodge_step a n p,← H.eTwoPure_hodge_step a n (a+n-p+1)]
  exact (H.eTwoPure a n).opposed p

/-- The induction is complete once the proved Deligne criterion is connected
to these actual complexified rational pages. -/
theorem pageStrictness_purity_zero_from_criterion
    (hcriterion : H.filtered.HasDelignePageCriterion) (r : ℕ) :
    H.filtered.PageStrictness r ∧
      (2 ≤ r → H.filtered.PagePurity r ∧ H.filtered.PageZeroDifferentials r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h0 : r=0
    · subst r
      refine ⟨?_,by omega⟩
      intro a n p
      exact H.eZeroDifferential_strict a n p
    by_cases h1 : r=1
    · subst r
      refine ⟨?_,by omega⟩
      intro a n p
      change FilteredLinearMap.Strict ((H.filtered.spectralDifferential 1 a n).baseChange ℂ)
        ((H.filtered.pageInductiveHodge 1 a n).step p)
        ((H.filtered.pageInductiveHodge 1 (a-1) (n+1)).step p)
      rw [← (H.filtered.pageThreeFiltrations_one a n p).1,
        ← (H.filtered.pageThreeFiltrations_one (a-1) (n+1) p).1]
      exact H.eOneDifferential_strict a n p
    have hr : 2 ≤ r := by omega
    have hpure : H.filtered.PagePurity r := by
      by_cases h2 : r=2
      · subst r
        exact H.eTwo_pagePurity
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hs : 2 ≤ s := by omega
      obtain ⟨hps,hzs⟩ := (ih s (by omega)).2 hs
      exact H.filtered.pagePurity_succ_of_zero s hps hzs
    have hcomp : H.filtered.PageFiltrationComparison r :=
      hcriterion r (fun s hs => (ih s hs).1)
    have hzero : H.filtered.PageZeroDifferentials r :=
      H.filtered.pageZeroDifferentials_of_purity r hr hpure hcomp
    exact ⟨H.filtered.pageStrictness_of_zero r hzero,fun _ => ⟨hpure,hzero⟩⟩

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
