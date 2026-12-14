import CodexAIGCSl2IntegerWeights

/-! The spectrum of B is integral in every finite-dimensional real sl2 module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_eigenvalue_integral {μ : ℝ}
    (hμ : (LieModule.toEnd ℝ RealSl2 V b).HasEigenvalue μ) :
    ∃ z : ℤ,(z:ℝ)=μ := by
  by_contra hn
  push Not at hn
  let B := LieModule.toEnd ℝ RealSl2 V b
  have hs : (⨆ z : ℤ,bookIntegerWeightSpace (V := V) z) ≤
      ⨆ ν : ℝ,⨆ (_ : ν≠μ),B.eigenspace ν := by
    apply iSup_le
    intro z
    exact le_iSup_of_le (z:ℝ) (le_iSup_of_le (hn z) le_rfl)
  have hd : Disjoint (B.eigenspace μ) ⊤ := by
    rw [← book_integer_weight_spaces_span (V := V)]
    exact (B.eigenspaces_iSupIndep μ).mono_right hs
  have hb : B.eigenspace μ=⊥ := by simpa using hd
  exact hμ hb

theorem book_real_weight_spaces_span :
    (⨆ μ : ℝ,(LieModule.toEnd ℝ RealSl2 V b).eigenspace μ)=⊤ := by
  apply le_antisymm le_top
  rw [← book_integer_weight_spaces_span (V := V)]
  apply iSup_le
  intro z
  exact le_iSup (fun μ : ℝ => (LieModule.toEnd ℝ RealSl2 V b).eigenspace μ) (z:ℝ)

end CodexAIGC.MixedHodge.Sl2Lefschetz

