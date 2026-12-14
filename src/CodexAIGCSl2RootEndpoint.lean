import CodexAIGCSl2PrimitiveOperators

/-! Nilpotent root strings reach a nonzero kernel endpoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem nilpotent_root_endpoint (F : Module.End K V) (hF : IsNilpotent F)
    {v : V} (hv : v≠0) :
    ∃ n : ℕ,(F^n) v≠0 ∧ (F^(n+1)) v=0 := by
  classical
  have hex : ∃ n : ℕ,(F^n) v=0 := by
    obtain ⟨n,hn⟩ := hF
    exact ⟨n,by rw [hn]; rfl⟩
  have hn : Nat.find hex≠0 := by
    intro h
    have hz := Nat.find_spec hex
    rw [h,pow_zero,Module.End.one_apply] at hz
    exact hv hz
  obtain ⟨n,hEq⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨n,?_,?_⟩
  · exact Nat.find_min hex (by omega)
  · simpa only [hEq] using Nat.find_spec hex

end CodexAIGC.MixedHodge.Sl2Lefschetz
