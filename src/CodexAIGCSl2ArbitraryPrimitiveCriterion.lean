import CodexAIGCSl2PrimitiveCriterion

/-! The corrected primitive criterion for an arbitrary real eigenvalue. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_primitive_iff_exists_integer_raising_power_zero {μ : ℝ} {x : V}
    (hne : x≠0) (hx : ⁅b,x⁆=μ • x) :
    ⁅lambda,x⁆=0 ↔ ∃ m : ℕ,μ=-(m:ℝ) ∧ ((raising (V := V) ell)^(m+1)) x=0 := by
  constructor
  · intro hp
    let P := bookPrimitiveVector hne hp hx
    obtain ⟨m,hm⟩ := P.weight_eq_neg_nat bookBasis_triple
    exact ⟨m,hm,P.raising_top_succ_zero bookBasis_triple hm⟩
  · rintro ⟨m,hm,hL⟩
    apply (book_primitive_iff_raising_power_zero m x (by simpa only [hm] using hx)).mpr hL

end CodexAIGC.MixedHodge.Sl2Lefschetz
