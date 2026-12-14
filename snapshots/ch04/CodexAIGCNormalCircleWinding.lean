import CodexAIGCNormalCircleCovering

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.NormalCircleWinding

open Function

/-- A nonzero integral winding on the unit-period additive circle has
no continuous real lift. The proof uses uniqueness for the actual covering. -/
theorem lift_iff (n : ℤ) :
    (∃ g : C(AddCircle (1 : ℝ), ℝ),
      ∀ x, ((g x : ℝ) : AddCircle (1 : ℝ)) = n • x) ↔ n = 0 := by
  constructor
  · rintro ⟨g, hg⟩
    let p : ℝ → AddCircle (1 : ℝ) := (↑)
    let hp := AddCircle.isCoveringMap_coe (1 : ℝ)
    let h := g ∘ p
    let u (x : ℝ) := h x - h 0
    let v (x : ℝ) := n • x
    have hh : Continuous h := g.continuous.comp hp.continuous
    have hu : Continuous u := hh.sub continuous_const
    have hv : Continuous v := by
      have hV : v = (fun _ : ℝ => (n : ℝ)) * id := by
        funext x
        simp only [v, Pi.mul_apply, id_eq, zsmul_eq_mul]
      rw [hV]
      exact continuous_const.mul continuous_id
    have hp_h (x : ℝ) : p (h x) = n • p x := hg (p x)
    have hp_h0 : p (h 0) = 0 := by
      rw [hp_h]
      change n • ((0 : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [AddCircle.coe_zero, smul_zero]
    have he : p ∘ u = p ∘ v := by
      funext x
      change ((h x - h 0 : ℝ) : AddCircle (1 : ℝ)) =
        ((n • x : ℝ) : AddCircle (1 : ℝ))
      rw [AddCircle.coe_sub, AddCircle.coe_zsmul]
      change p (h x) - p (h 0) = n • p x
      rw [hp_h0, sub_zero, hp_h]
    have huv : u = v := hp.eq_of_comp_eq hu hv he 0 (by simp [u, v])
    have hperiod : p 1 = p 0 := (AddCircle.coe_period (p := (1 : ℝ))).trans
      (AddCircle.coe_zero (p := (1 : ℝ))).symm
    have hp' : h 1 = h 0 := congrArg g hperiod
    have hn := congrFun huv 1
    change h 1 - h 0 = n • (1 : ℝ) at hn
    rw [hp', sub_self, zsmul_eq_mul, mul_one] at hn
    exact_mod_cast hn.symm
  · rintro rfl
    refine ⟨ContinuousMap.const _ (0 : ℝ), fun x => ?_⟩
    change ((0 : ℝ) : AddCircle (1 : ℝ)) = (0 : ℤ) • x
    rw [AddCircle.coe_zero, zero_smul]

/-- The power map on the chapter's normalized normal circle admits a lift
precisely at winding zero. -/
theorem positive_loop_lift_iff (n : ℤ) :
    (∃ g : C(Circle, ℝ), ∀ z, NormalCircleCovering.cover (g z) = z ^ n) ↔ n = 0 := by
  constructor
  · rintro ⟨g, hg⟩
    let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
    apply (lift_iff n).1
    refine ⟨g.comp ⟨e, e.continuous⟩, ?_⟩
    intro x
    apply e.injective
    change NormalCircleCovering.cover (g (e x)) = e (n • x)
    rw [hg]
    simp only [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul]
  · rintro rfl
    refine ⟨ContinuousMap.const _ (0 : ℝ), fun z => ?_⟩
    change NormalCircleCovering.cover 0 = z ^ (0 : ℤ)
    simp [NormalCircleCovering.cover, AddCircle.homeomorphCircle_apply]

#print axioms lift_iff
#print axioms positive_loop_lift_iff

end CodexAIGC.NormalCircleWinding

