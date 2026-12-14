import CodexAIGCSl2Nilpotency

/-! Propagation of a commuting annihilator from a nilpotent operator's kernel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem commuting_kernel_annihilator_pow (E G : Module.End K V)
    (hc : Commute E G) (hk : ∀ v : V,E v=0 → G v=0)
    (n : ℕ) {v : V} (hv : (E^n) v=0) : (G^n) v=0 := by
  induction n generalizing v with
  | zero => simpa using hv
  | succ n ih =>
    have hev : (E^n) (E v)=0 := by
      simpa only [← Module.End.mul_apply,← pow_succ] using hv
    have hg : E ((G^n) v)=0 := by
      rw [← Module.End.mul_apply,(hc.pow_right n).eq,Module.End.mul_apply]
      exact ih hev
    simpa only [pow_succ',Module.End.mul_apply] using hk ((G^n) v) hg

theorem commuting_kernel_annihilator_nilpotent (E G : Module.End K V)
    (hc : Commute E G) (hk : ∀ v : V,E v=0 → G v=0)
    (hn : IsNilpotent E) : IsNilpotent G := by
  obtain ⟨n,hn⟩ := hn
  refine ⟨n,?_⟩
  ext v
  exact commuting_kernel_annihilator_pow E G hc hk n (by rw [hn]; rfl)

end CodexAIGC.MixedHodge.Sl2Lefschetz
