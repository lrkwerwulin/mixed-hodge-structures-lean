import CodexAIGCSl2FiniteSpectrum

/-! Every eigenvalue belongs to any finite eigenspace family spanning the space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem eigenvalue_mem_of_finite_eigenspaces_span {ι : Type*}
    (B : Module.End ℝ V) (s : Finset ι) (μ : ι → ℝ)
    (hs : (⨆ j ∈ s,B.eigenspace (μ j))=⊤) {ν : ℝ} (hν : B.HasEigenvalue ν) :
    ∃ j : ι,j∈s ∧ μ j=ν := by
  by_contra hn
  push Not at hn
  have hsub : (⨆ j ∈ s,B.eigenspace (μ j)) ≤
      ⨆ r : ℝ,⨆ (_ : r≠ν),B.eigenspace r := by
    apply iSup_le
    intro j
    apply iSup_le
    intro hj
    exact le_iSup_of_le (μ j) (le_iSup_of_le (hn j hj) le_rfl)
  have hd : Disjoint (B.eigenspace ν) ⊤ := by
    rw [← hs]
    exact (B.eigenspaces_iSupIndep ν).mono_right hsub
  have hb : B.eigenspace ν=⊥ := by simpa using hd
  exact hν hb

end CodexAIGC.MixedHodge.Sl2Lefschetz

