import CodexAIGCFieldMixedStrictness
import CodexAIGCBifilteredStrictness
import CodexAIGCCoefficientSubquotientHelpers
noncomputable section
namespace CodexAIGC.MixedHodge
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V V' : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']

namespace FieldMixedHodgeStructure

/-- Both filtration inequalities select exactly their common Deligne indices. -/
theorem bifiltered_step_eq_iSup (H : FieldMixedHodgeStructure K V) (p n : ℤ) :
    H.hodge.step p ⊓ H.weight.fieldComplexify.step n =
      ⨆ i : {i : ℤ × ℤ // p ≤ i.1 ∧ i.1 + i.2 ≤ n},
        H.deligneComponent i.val.1 i.val.2 := by
  rw [H.deligne_hodge_eq_iSup p, H.deligne_weight_eq_iSup n]
  simp only [iSup_subtype]
  exact splitFamily_biSup_inf (fun i : ℤ × ℤ => H.deligneComponent i.1 i.2)
    H.deligneComponents_isInternal.submodule_iSupIndep
    {i : ℤ × ℤ | p ≤ i.1} {i : ℤ × ℤ | i.1 + i.2 ≤ n}

end FieldMixedHodgeStructure

namespace FieldMixedHodgeMorphism
variable {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'}

/-- A mixed Hodge morphism is strict for the intersection of the two actual filtration steps. -/
theorem strict_bifiltered_step (f : FieldMixedHodgeMorphism H H') (p n : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.hodge.step p ⊓ H.weight.fieldComplexify.step n)
      (H'.hodge.step p ⊓ H'.weight.fieldComplexify.step n) := by
  unfold CodexAIGC.FilteredLinearMap.Strict
  rw [H.bifiltered_step_eq_iSup p n, H'.bifiltered_step_eq_iSup p n]
  exact splitFamily_strict_map_subtype
    (fun i : ℤ × ℤ => H.deligneComponent i.1 i.2)
    (fun i : ℤ × ℤ => H'.deligneComponent i.1 i.2)
    H.deligneComponents_isInternal H'.deligneComponents_isInternal
    (f.linear.baseChange ℂ) (fun i => f.deligneComponent_map_le i.1 i.2)
    {i : ℤ × ℤ | p ≤ i.1 ∧ i.1 + i.2 ≤ n}

theorem bifiltered_step_map_eq (f : FieldMixedHodgeMorphism H H') (p n : ℤ) :
    (H.hodge.step p ⊓ H.weight.fieldComplexify.step n).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓
        (H'.hodge.step p ⊓ H'.weight.fieldComplexify.step n) :=
  f.strict_bifiltered_step p n

/-- An image vector simultaneously in both target steps has a lift simultaneously in both source steps. -/
theorem lift_bifiltered_step (f : FieldMixedHodgeMorphism H H') (p n : ℤ)
    {y : FieldComplexification.Carrier (K:=K) V'} (hy : y ∈ LinearMap.range (f.linear.baseChange ℂ))
    (hF : y ∈ H'.hodge.step p) (hW : y ∈ H'.weight.fieldComplexify.step n) :
    ∃ x, x ∈ H.hodge.step p ∧ x ∈ H.weight.fieldComplexify.step n ∧ f.linear.baseChange ℂ x = y := by
  obtain ⟨x, hx, hxy⟩ := (f.strict_bifiltered_step p n).lift hy ⟨hF, hW⟩
  exact ⟨x, hx.1, hx.2, hxy⟩

/-- Strictness for the sum is proved using the union of the actual Deligne indices. -/
theorem strict_hodge_weight_sup (f : FieldMixedHodgeMorphism H H') (p n : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.hodge.step p ⊔ H.weight.fieldComplexify.step n)
      (H'.hodge.step p ⊔ H'.weight.fieldComplexify.step n) := by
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
theorem cokernel_bifiltered_map_eq (f : FieldMixedHodgeMorphism H H') (p n : ℤ) :
    (H'.hodge.step p ⊓ H'.weight.fieldComplexify.step n).map
        ((LinearMap.range f.linear).mkQ.baseChange ℂ) =
      (H'.hodge.step p).map ((LinearMap.range f.linear).mkQ.baseChange ℂ) ⊓
        (H'.weight.fieldComplexify.step n).map ((LinearMap.range f.linear).mkQ.baseChange ℂ) := by
  apply quotient_map_inf_of_strict_sup (f.linear.baseChange ℂ)
    ((LinearMap.range f.linear).mkQ.baseChange ℂ)
    (H.hodge.step p) (H.weight.fieldComplexify.step n)
  · rw [Coefficient.quotient_projection_kernel, Coefficient.range_embedding_range]
  · rw [f.strict_hodge_step p]
    exact inf_le_right
  · rw [f.strict_weight_complex_step n]
    exact inf_le_right
  · exact f.strict_hodge_weight_sup p n

end FieldMixedHodgeMorphism
end CodexAIGC.MixedHodge




