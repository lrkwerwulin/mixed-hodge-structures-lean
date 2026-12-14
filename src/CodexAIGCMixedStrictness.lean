import CodexAIGCDeligneDecomposition
import CodexAIGCPureMorphisms
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Strictness for maps respecting actual internal direct-sum families. -/
noncomputable section
namespace CodexAIGC.MixedHodge

section SplitFamilies
variable {K M N ι : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [DecidableEq ι]

/-- Any subfamily and its complementary subfamily are complementary subspaces. -/
theorem splitFamily_isCompl (A : ι → Submodule K M) (hA : DirectSum.IsInternal A)
    (s : Set ι) :
    IsCompl (⨆ i ∈ s, A i) (⨆ i ∈ sᶜ, A i) := by
  constructor
  · exact hA.submodule_iSupIndep.disjoint_biSup_biSup disjoint_compl_right
  · rw [codisjoint_iff, ← iSup_union, Set.union_compl_self]
    simpa only [Set.mem_univ, iSup_true] using hA.submodule_iSup_eq_top

omit [DecidableEq ι] in
/-- Component preservation implies preservation of every indexed subfamily. -/
theorem splitFamily_map_le (A : ι → Submodule K M) (B : ι → Submodule K N)
    (f : M →ₗ[K] N) (hf : ∀ i, (A i).map f ≤ B i) (s : Set ι) :
    (⨆ i ∈ s, A i).map f ≤ ⨆ i ∈ s, B i := by
  simp only [Submodule.map_iSup]
  exact iSup₂_mono (fun i _ => hf i)

/-- Strictness follows from actual internal decompositions and preservation of the same indices. -/
theorem splitFamily_strict_map (A : ι → Submodule K M) (B : ι → Submodule K N)
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B)
    (f : M →ₗ[K] N) (hf : ∀ i, (A i).map f ≤ B i) (s : Set ι) :
    CodexAIGC.FilteredLinearMap.Strict f (⨆ i ∈ s, A i) (⨆ i ∈ s, B i) := by
  exact CodexAIGC.FilteredLinearMap.strict_of_isCompl f
    (⨆ i ∈ s, A i) (⨆ i ∈ sᶜ, A i)
    (⨆ i ∈ s, B i) (⨆ i ∈ sᶜ, B i)
    (splitFamily_isCompl A hA s) (splitFamily_isCompl B hB s)
    (fun x hx => splitFamily_map_le A B f hf s ⟨x, hx, rfl⟩)
    (fun x hx => splitFamily_map_le A B f hf sᶜ ⟨x, hx, rfl⟩)

/-- A subtype-indexed form matching the filtration reconstruction APIs. -/
theorem splitFamily_strict_map_subtype (A : ι → Submodule K M) (B : ι → Submodule K N)
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B)
    (f : M →ₗ[K] N) (hf : ∀ i, (A i).map f ≤ B i) (s : Set ι) :
    CodexAIGC.FilteredLinearMap.Strict f (⨆ i : s, A i) (⨆ i : s, B i) := by
  simpa only [iSup_subtype] using splitFamily_strict_map A B hA hB f hf s

/-- The same mechanism gives strictness on each individual summand. -/
theorem splitFamily_strict_component (A : ι → Submodule K M) (B : ι → Submodule K N)
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B)
    (f : M →ₗ[K] N) (hf : ∀ i, (A i).map f ≤ B i) (i : ι) :
    CodexAIGC.FilteredLinearMap.Strict f (A i) (B i) := by
  simpa using splitFamily_strict_map A B hA hB f hf {i}

end SplitFamilies
section RationalDescent
open Complexification
variable {V V' : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup V'] [Module ℚ V']

/-- Strictness of actual complexifications descends to the original rational subspaces. -/
theorem rational_strict_of_complexification (f : V →ₗ[ℚ] V')
    (P : Submodule ℚ V) (Q : Submodule ℚ V')
    (hc : CodexAIGC.FilteredLinearMap.Strict (f.baseChange ℂ)
      (P.baseChange ℂ) (Q.baseChange ℂ)) :
    CodexAIGC.FilteredLinearMap.Strict f P Q := by
  have hmap : (P.map f).baseChange ℂ = (P.baseChange ℂ).map (f.baseChange ℂ) :=
    baseChange_map f P
  have hrange : (LinearMap.range f).baseChange ℂ = LinearMap.range (f.baseChange ℂ) := by
    simpa only [Submodule.map_top, Submodule.baseChange_top] using
      baseChange_map f (⊤ : Submodule ℚ V)
  have hpres : P.map f ≤ Q := by
    apply (Submodule.baseChange_le_iff (A := ℂ)).mp
    rw [hmap, hc]
    exact inf_le_right
  apply le_antisymm
  · exact le_inf (by rintro y ⟨x, hx, rfl⟩; exact ⟨x, rfl⟩) hpres
  · apply (Submodule.baseChange_le_iff (A := ℂ)).mp
    rw [hmap, hc]
    apply le_inf
    · rw [← hrange]
      exact Submodule.baseChange_mono ℂ inf_le_left
    · exact Submodule.baseChange_mono ℂ inf_le_right

end RationalDescent
namespace MixedHodgeMorphism
open Complexification
variable {V V' : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
  {H : MixedHodgeStructure V} {H' : MixedHodgeStructure V'}

/-- Actual mixed Hodge morphisms are strict on the proved Deligne components. -/
theorem strict_deligneComponent (f : MixedHodgeMorphism H H') (p q : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.deligneComponent p q) (H'.deligneComponent p q) :=
  splitFamily_strict_component
    (fun i : ℤ × ℤ => H.deligneComponent i.1 i.2)
    (fun i : ℤ × ℤ => H'.deligneComponent i.1 i.2)
    H.deligneComponents_isInternal H'.deligneComponents_isInternal
    (f.linear.baseChange ℂ) (fun i => f.deligneComponent_map_le i.1 i.2) (p, q)

/-- Strictness for the complexified weight filtration follows from its actual Deligne decomposition. -/
theorem strict_weight_complex_step (f : MixedHodgeMorphism H H') (n : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.weight.complexify.step n) (H'.weight.complexify.step n) := by
  unfold CodexAIGC.FilteredLinearMap.Strict
  rw [H.deligne_weight_eq_iSup n, H'.deligne_weight_eq_iSup n]
  exact splitFamily_strict_map_subtype
    (fun i : ℤ × ℤ => H.deligneComponent i.1 i.2)
    (fun i : ℤ × ℤ => H'.deligneComponent i.1 i.2)
    H.deligneComponents_isInternal H'.deligneComponents_isInternal
    (f.linear.baseChange ℂ) (fun i => f.deligneComponent_map_le i.1 i.2)
    {i : ℤ × ℤ | i.1 + i.2 ≤ n}

/-- Weight strictness holds on the original rational vector spaces, by faithful descent. -/
theorem strict_weight_step (f : MixedHodgeMorphism H H') (n : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict f.linear (H.weight.step n) (H'.weight.step n) :=
  rational_strict_of_complexification f.linear (H.weight.step n) (H'.weight.step n)
    (f.strict_weight_complex_step n)

theorem weight_step_map_eq (f : MixedHodgeMorphism H H') (n : ℤ) :
    (H.weight.step n).map f.linear = LinearMap.range f.linear ⊓ H'.weight.step n :=
  f.strict_weight_step n

theorem weight_complex_step_map_eq (f : MixedHodgeMorphism H H') (n : ℤ) :
    (H.weight.complexify.step n).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓ H'.weight.complexify.step n :=
  f.strict_weight_complex_step n

theorem deligneComponent_map_eq (f : MixedHodgeMorphism H H') (p q : ℤ) :
    (H.deligneComponent p q).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓ H'.deligneComponent p q :=
  f.strict_deligneComponent p q

/-- Hodge strictness follows from the proved recovery of every Hodge step from Deligne components. -/
theorem strict_hodge_step (f : MixedHodgeMorphism H H') (p : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.hodge.step p) (H'.hodge.step p) := by
  unfold CodexAIGC.FilteredLinearMap.Strict
  rw [H.deligne_hodge_eq_iSup p, H'.deligne_hodge_eq_iSup p]
  exact splitFamily_strict_map_subtype
    (fun i : ℤ × ℤ => H.deligneComponent i.1 i.2)
    (fun i : ℤ × ℤ => H'.deligneComponent i.1 i.2)
    H.deligneComponents_isInternal H'.deligneComponents_isInternal
    (f.linear.baseChange ℂ) (fun i => f.deligneComponent_map_le i.1 i.2)
    {i : ℤ × ℤ | p ≤ i.1}

theorem hodge_step_map_eq (f : MixedHodgeMorphism H H') (p : ℤ) :
    (H.hodge.step p).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓ H'.hodge.step p :=
  f.strict_hodge_step p

/-- An image vector in a Hodge step has a lift in the corresponding source step. -/
theorem lift_hodge_step (f : MixedHodgeMorphism H H') (p : ℤ)
    {y : Carrier V'} (hy : y ∈ LinearMap.range (f.linear.baseChange ℂ))
    (hF : y ∈ H'.hodge.step p) :
    ∃ x, x ∈ H.hodge.step p ∧ f.linear.baseChange ℂ x = y :=
  (f.strict_hodge_step p).lift hy hF

/-- A rational image vector in a weight step has a rational lift in the source weight step. -/
theorem lift_weight_step (f : MixedHodgeMorphism H H') (n : ℤ)
    {y : V'} (hy : y ∈ LinearMap.range f.linear) (hW : y ∈ H'.weight.step n) :
    ∃ x, x ∈ H.weight.step n ∧ f.linear x = y :=
  (f.strict_weight_step n).lift hy hW

end MixedHodgeMorphism
end CodexAIGC.MixedHodge






