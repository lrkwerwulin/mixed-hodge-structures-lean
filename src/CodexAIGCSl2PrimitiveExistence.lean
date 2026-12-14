import CodexAIGCSl2BookPrimitiveDiagonalization

/-! Every nonzero finite-dimensional real matrix-sl2 module has a primitive
integer-weight vector; no triangularizability is an assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem exists_nonzero_kernel_of_nilpotent [Nontrivial V]
    (E : Module.End ℝ V) (hE : IsNilpotent E) :
    ∃ v : V, v≠0 ∧ E v=0 := by
  by_contra hn
  push Not at hn
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  have hp : ∀ n : ℕ, (E^n) v≠0 := by
    intro n
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      simpa only [pow_succ',Module.End.mul_apply] using hn ((E^n) v) ih
  obtain ⟨n,he⟩ := hE
  exact hp n (by rw [he]; rfl)

variable [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V]
  [FiniteDimensional ℝ V] [Nontrivial V]

theorem book_exists_primitive_integer_weight :
    ∃ m : ℕ, ∃ w : V, PrimitiveWeightVector (-b) lambda w (-(m:ℝ)) := by
  obtain ⟨u,hu,he⟩ := exists_nonzero_kernel_of_nilpotent
    (LieModule.toEnd ℝ RealSl2 V lambda) book_lowering_isNilpotent
  letI : Nontrivial (primitiveSpace (V := V) lambda) :=
    ⟨⟨⟨u,he⟩,0,fun h => hu (congrArg Subtype.val h)⟩⟩
  obtain ⟨n,hn⟩ := book_primitive_integer_decomposition (V := V)
  have hsome : ∃ j : ℕ, j∈Finset.range n ∧
      (bookPrimitiveCartan (V := V)).eigenspace (j:ℝ)≠⊥ := by
    by_contra hc
    push Not at hc
    have hb : (⨆ j ∈ Finset.range n,
        (bookPrimitiveCartan (V := V)).eigenspace (j:ℝ))=⊥ := by
      apply le_antisymm
      · apply iSup_le
        intro j
        apply iSup_le
        intro hj
        rw [hc j hj]
      · exact bot_le
    rw [hb] at hn
    exact bot_ne_top hn
  obtain ⟨m,_,hm⟩ := hsome
  obtain ⟨w,hw⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hm
  refine ⟨m,(w:V),bookPrimitiveVector ?_ w.property ?_⟩
  · intro hz
    exact hw.2 (Subtype.ext hz)
  · have hh := congrArg Subtype.val hw.apply_eq_smul
    change ⁅-b,(w:V)⁆=(m:ℝ) • (w:V) at hh
    rw [neg_lie] at hh
    have hB : ⁅b,(w:V)⁆=-(m:ℝ) • (w:V) := by
      simpa only [neg_neg,neg_smul] using congrArg Neg.neg hh
    exact hB

end CodexAIGC.MixedHodge.Sl2Lefschetz
