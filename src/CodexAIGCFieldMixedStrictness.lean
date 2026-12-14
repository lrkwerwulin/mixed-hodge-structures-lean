import CodexAIGCFieldDeligneDecomposition
import CodexAIGCMixedStrictness
noncomputable section
namespace CodexAIGC.MixedHodge
section FieldDescent
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℂ]
variable {V V' : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V']

/-- Strictness of actual complexifications descends to the original rational subspaces. -/
theorem field_strict_of_complexification (f : V →ₗ[K] V')
    (P : Submodule K V) (Q : Submodule K V')
    (hc : CodexAIGC.FilteredLinearMap.Strict (f.baseChange ℂ)
      (P.baseChange ℂ) (Q.baseChange ℂ)) :
    CodexAIGC.FilteredLinearMap.Strict f P Q := by
  have hmap : (P.map f).baseChange ℂ = (P.baseChange ℂ).map (f.baseChange ℂ) :=
    baseChange_map f P
  have hrange : (LinearMap.range f).baseChange ℂ = LinearMap.range (f.baseChange ℂ) := by
    simpa only [Submodule.map_top, Submodule.baseChange_top] using
      baseChange_map f (⊤ : Submodule K V)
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

end FieldDescent
namespace FieldMixedHodgeMorphism
open FieldComplexification
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V V' : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'}

/-- Actual mixed Hodge morphisms are strict on the proved Deligne components. -/
theorem strict_deligneComponent (f : FieldMixedHodgeMorphism H H') (p q : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.deligneComponent p q) (H'.deligneComponent p q) :=
  splitFamily_strict_component
    (fun i : ℤ × ℤ => H.deligneComponent i.1 i.2)
    (fun i : ℤ × ℤ => H'.deligneComponent i.1 i.2)
    H.deligneComponents_isInternal H'.deligneComponents_isInternal
    (f.linear.baseChange ℂ) (fun i => f.deligneComponent_map_le i.1 i.2) (p, q)

/-- Strictness for the complexified weight filtration follows from its actual Deligne decomposition. -/
theorem strict_weight_complex_step (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict (f.linear.baseChange ℂ)
      (H.weight.fieldComplexify.step n) (H'.weight.fieldComplexify.step n) := by
  unfold CodexAIGC.FilteredLinearMap.Strict
  rw [H.deligne_weight_eq_iSup n, H'.deligne_weight_eq_iSup n]
  exact splitFamily_strict_map_subtype
    (fun i : ℤ × ℤ => H.deligneComponent i.1 i.2)
    (fun i : ℤ × ℤ => H'.deligneComponent i.1 i.2)
    H.deligneComponents_isInternal H'.deligneComponents_isInternal
    (f.linear.baseChange ℂ) (fun i => f.deligneComponent_map_le i.1 i.2)
    {i : ℤ × ℤ | i.1 + i.2 ≤ n}

/-- Weight strictness holds on the original rational vector spaces, by faithful descent. -/
theorem strict_weight_step (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict f.linear (H.weight.step n) (H'.weight.step n) :=
  field_strict_of_complexification f.linear (H.weight.step n) (H'.weight.step n)
    (f.strict_weight_complex_step n)

theorem weight_step_map_eq (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    (H.weight.step n).map f.linear = LinearMap.range f.linear ⊓ H'.weight.step n :=
  f.strict_weight_step n

theorem weight_complex_step_map_eq (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    (H.weight.fieldComplexify.step n).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓ H'.weight.fieldComplexify.step n :=
  f.strict_weight_complex_step n

theorem deligneComponent_map_eq (f : FieldMixedHodgeMorphism H H') (p q : ℤ) :
    (H.deligneComponent p q).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓ H'.deligneComponent p q :=
  f.strict_deligneComponent p q

/-- Hodge strictness follows from the proved recovery of every Hodge step from Deligne components. -/
theorem strict_hodge_step (f : FieldMixedHodgeMorphism H H') (p : ℤ) :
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

theorem hodge_step_map_eq (f : FieldMixedHodgeMorphism H H') (p : ℤ) :
    (H.hodge.step p).map (f.linear.baseChange ℂ) =
      LinearMap.range (f.linear.baseChange ℂ) ⊓ H'.hodge.step p :=
  f.strict_hodge_step p

/-- An image vector in a Hodge step has a lift in the corresponding source step. -/
theorem lift_hodge_step (f : FieldMixedHodgeMorphism H H') (p : ℤ)
    {y : FieldComplexification.Carrier (K:=K) V'} (hy : y ∈ LinearMap.range (f.linear.baseChange ℂ))
    (hF : y ∈ H'.hodge.step p) :
    ∃ x, x ∈ H.hodge.step p ∧ f.linear.baseChange ℂ x = y :=
  (f.strict_hodge_step p).lift hy hF

/-- A rational image vector in a weight step has a rational lift in the source weight step. -/
theorem lift_weight_step (f : FieldMixedHodgeMorphism H H') (n : ℤ)
    {y : V'} (hy : y ∈ LinearMap.range f.linear) (hW : y ∈ H'.weight.step n) :
    ∃ x, x ∈ H.weight.step n ∧ f.linear x = y :=
  (f.strict_weight_step n).lift hy hW

end FieldMixedHodgeMorphism
end CodexAIGC.MixedHodge






