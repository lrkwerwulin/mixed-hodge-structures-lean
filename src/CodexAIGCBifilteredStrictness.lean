import CodexAIGCMixedStrictness
import CodexAIGCPureSubquotients

/-! Genuine simultaneous strictness from the actual Deligne decomposition. -/
noncomputable section
namespace CodexAIGC.MixedHodge

section SplitFamilies
variable {K M N ι : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Independent subfamilies obey the Boolean intersection formula inside the submodule lattice. -/
theorem splitFamily_biSup_inf (A : ι → Submodule K M) (hA : iSupIndep A)
    (s t : Set ι) :
    (⨆ i ∈ s, A i) ⊓ (⨆ i ∈ t, A i) = ⨆ i ∈ s ∩ t, A i := by
  classical
  have hset : (s ∩ t) ∪ (s \ t) = s := by
    ext i
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hsplit : (⨆ i ∈ s, A i) = (⨆ i ∈ s ∩ t, A i) ⊔ (⨆ i ∈ s \ t, A i) := by
    rw [← iSup_union, hset]
  have hsub : (⨆ i ∈ s ∩ t, A i) ≤ ⨆ i ∈ t, A i := by
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    exact le_iSup_of_le i (le_iSup_of_le hi.2 le_rfl)
  have hdis : Disjoint (⨆ i ∈ s \ t, A i) (⨆ i ∈ t, A i) :=
    hA.disjoint_biSup_biSup (Set.disjoint_left.mpr (by intro i hi ht; exact hi.2 ht))
  rw [hsplit, sup_inf_assoc_of_le _ hsub, hdis.eq_bot, sup_bot_eq]

variable [DecidableEq ι]

/-- Simultaneous strictness follows from the shared decomposition, not from separate strictness. -/
theorem splitFamily_strict_intersection (A : ι → Submodule K M) (B : ι → Submodule K N)
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B)
    (f : M →ₗ[K] N) (hf : ∀ i, (A i).map f ≤ B i) (s t : Set ι) :
    CodexAIGC.FilteredLinearMap.Strict f
      ((⨆ i ∈ s, A i) ⊓ (⨆ i ∈ t, A i))
      ((⨆ i ∈ s, B i) ⊓ (⨆ i ∈ t, B i)) := by
  rw [splitFamily_biSup_inf A hA.submodule_iSupIndep,
    splitFamily_biSup_inf B hB.submodule_iSupIndep]
  exact splitFamily_strict_map A B hA hB f hf (s ∩ t)

/-- Unions of index sets give the corresponding strict sum of subspaces. -/
theorem splitFamily_strict_union (A : ι → Submodule K M) (B : ι → Submodule K N)
    (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B)
    (f : M →ₗ[K] N) (hf : ∀ i, (A i).map f ≤ B i) (s t : Set ι) :
    CodexAIGC.FilteredLinearMap.Strict f
      ((⨆ i ∈ s, A i) ⊔ (⨆ i ∈ t, A i))
      ((⨆ i ∈ s, B i) ⊔ (⨆ i ∈ t, B i)) := by
  rw [← iSup_union, ← iSup_union]
  exact splitFamily_strict_map A B hA hB f hf (s ∪ t)

/-- A quotient by the image of a map strict on the sum preserves this intersection. -/
theorem quotient_map_inf_of_strict_sup {T : Type*} [AddCommGroup T] [Module K T]
    (f : M →ₗ[K] N) (q : N →ₗ[K] T) (P Q : Submodule K M) (A B : Submodule K N)
    (hker : LinearMap.ker q = LinearMap.range f)
    (hP : P.map f ≤ A) (hQ : Q.map f ≤ B)
    (hs : CodexAIGC.FilteredLinearMap.Strict f (P ⊔ Q) (A ⊔ B)) :
    (A ⊓ B).map q = A.map q ⊓ B.map q := by
  apply le_antisymm (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right))
  rintro z ⟨⟨a, ha, hqa⟩, ⟨b, hb, hqb⟩⟩
  have habker : a-b ∈ LinearMap.ker q := by
    change q (a-b) = 0
    rw [map_sub, hqa, hqb, sub_self]
  have habrange : a-b ∈ LinearMap.range f := by rwa [hker] at habker
  obtain ⟨x, hx, hfx⟩ := hs.lift habrange (Submodule.sub_mem_sup ha hb)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
  have hfu : f u ∈ A := hP ⟨u, hu, rfl⟩
  have hfv : f v ∈ B := hQ ⟨v, hv, rfl⟩
  have heq : a-f u = b+f v := by
    rw [← huv, map_add] at hfx
    apply sub_eq_iff_eq_add.mpr
    have hh := congrArg (fun t => t+b) hfx
    simp only [sub_add_cancel] at hh
    exact hh.symm.trans (by ac_rfl)
  refine ⟨a-f u, ⟨A.sub_mem ha hfu, ?_⟩, ?_⟩
  · rw [heq]
    exact B.add_mem hb hfv
  · have hqu : q (f u) = 0 := by
      have hh : f u ∈ LinearMap.ker q := by rw [hker]; exact ⟨u,rfl⟩
      exact hh
    rw [map_sub, hqu, sub_zero, hqa]

end SplitFamilies

open Complexification
variable {V V' : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']

namespace MixedHodgeStructure

/-- Both filtration inequalities select exactly their common Deligne indices. -/
theorem bifiltered_step_eq_iSup (H : MixedHodgeStructure V) (p n : ℤ) :
    H.hodge.step p ⊓ H.weight.complexify.step n =
      ⨆ i : {i : ℤ × ℤ // p ≤ i.1 ∧ i.1 + i.2 ≤ n},
        H.deligneComponent i.val.1 i.val.2 := by
  rw [H.deligne_hodge_eq_iSup p, H.deligne_weight_eq_iSup n]
  simp only [iSup_subtype]
  exact splitFamily_biSup_inf (fun i : ℤ × ℤ => H.deligneComponent i.1 i.2)
    H.deligneComponents_isInternal.submodule_iSupIndep
    {i : ℤ × ℤ | p ≤ i.1} {i : ℤ × ℤ | i.1 + i.2 ≤ n}

end MixedHodgeStructure

namespace MixedHodgeMorphism
variable {H : MixedHodgeStructure V} {H' : MixedHodgeStructure V'}

/-- A mixed Hodge morphism is strict for the intersection of the two actual filtration steps. -/
theorem strict_bifiltered_step (f : MixedHodgeMorphism H H') (p n : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.hodge.step p ⊓ H.weight.complexify.step n)
      (H'.hodge.step p ⊓ H'.weight.complexify.step n) := by
  unfold CodexAIGC.FilteredLinearMap.Strict
  rw [H.bifiltered_step_eq_iSup p n, H'.bifiltered_step_eq_iSup p n]
  exact splitFamily_strict_map_subtype
    (fun i : ℤ × ℤ => H.deligneComponent i.1 i.2)
    (fun i : ℤ × ℤ => H'.deligneComponent i.1 i.2)
    H.deligneComponents_isInternal H'.deligneComponents_isInternal
    (f.linear.baseChange ℂ) (fun i => f.deligneComponent_map_le i.1 i.2)
    {i : ℤ × ℤ | p ≤ i.1 ∧ i.1 + i.2 ≤ n}

theorem bifiltered_step_map_eq (f : MixedHodgeMorphism H H') (p n : ℤ) :
    (H.hodge.step p ⊓ H.weight.complexify.step n).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓
        (H'.hodge.step p ⊓ H'.weight.complexify.step n) :=
  f.strict_bifiltered_step p n

/-- An image vector simultaneously in both target steps has a lift simultaneously in both source steps. -/
theorem lift_bifiltered_step (f : MixedHodgeMorphism H H') (p n : ℤ)
    {y : Carrier V'} (hy : y ∈ LinearMap.range (f.linear.baseChange ℂ))
    (hF : y ∈ H'.hodge.step p) (hW : y ∈ H'.weight.complexify.step n) :
    ∃ x, x ∈ H.hodge.step p ∧ x ∈ H.weight.complexify.step n ∧ f.linear.baseChange ℂ x = y := by
  obtain ⟨x, hx, hxy⟩ := (f.strict_bifiltered_step p n).lift hy ⟨hF, hW⟩
  exact ⟨x, hx.1, hx.2, hxy⟩

/-- Strictness for the sum is proved using the union of the actual Deligne indices. -/
theorem strict_hodge_weight_sup (f : MixedHodgeMorphism H H') (p n : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.hodge.step p ⊔ H.weight.complexify.step n)
      (H'.hodge.step p ⊔ H'.weight.complexify.step n) := by
  rw [H.deligne_hodge_eq_iSup, H.deligne_weight_eq_iSup,
    H'.deligne_hodge_eq_iSup, H'.deligne_weight_eq_iSup]
  simp only [iSup_subtype]
  exact splitFamily_strict_union
    (fun i : ℤ × ℤ => H.deligneComponent i.1 i.2)
    (fun i : ℤ × ℤ => H'.deligneComponent i.1 i.2)
    H.deligneComponents_isInternal H'.deligneComponents_isInternal
    (f.linear.baseChange ℂ) (fun i => f.deligneComponent_map_le i.1 i.2)
    {i : ℤ × ℤ | p ≤ i.1} {i : ℤ × ℤ | i.1+i.2 ≤ n}

/-- The actual rational cokernel projection preserves the Hodge/weight intersection. -/
theorem cokernel_bifiltered_map_eq (f : MixedHodgeMorphism H H') (p n : ℤ) :
    (H'.hodge.step p ⊓ H'.weight.complexify.step n).map
        ((LinearMap.range f.linear).mkQ.baseChange ℂ) =
      (H'.hodge.step p).map ((LinearMap.range f.linear).mkQ.baseChange ℂ) ⊓
        (H'.weight.complexify.step n).map ((LinearMap.range f.linear).mkQ.baseChange ℂ) := by
  apply quotient_map_inf_of_strict_sup (f.linear.baseChange ℂ)
    ((LinearMap.range f.linear).mkQ.baseChange ℂ)
    (H.hodge.step p) (H.weight.complexify.step n)
  · rw [rational_quotient_projection_kernel, rational_range_embedding_range]
  · rw [f.strict_hodge_step p]
    exact inf_le_right
  · rw [f.strict_weight_complex_step n]
    exact inf_le_right
  · exact f.strict_hodge_weight_sup p n

end MixedHodgeMorphism
end CodexAIGC.MixedHodge




