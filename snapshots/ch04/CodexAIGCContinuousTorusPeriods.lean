import CodexAIGCContinuousCircleQuotientKernel

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.ContinuousTorusPeriods

variable {B ι : Type} [TopologicalSpace B] [PreconnectedSpace B]

private def shift (k : ι → ℤ) (z : B × (ι → ℝ)) : B × (ι → ℝ) :=
  (z.1, fun i => z.2 i + (k i : ℝ))

private theorem continuous_shift (k : ι → ℤ) : Continuous (shift (B := B) k) :=
  continuous_fst.prodMk (continuous_pi (fun i =>
    ((continuous_apply i).comp continuous_snd).add continuous_const))

private theorem shift_add (k l : ι → ℤ) (z : B × (ι → ℝ)) :
    shift (k+l) z = shift k (shift l z) := by
  refine Prod.ext rfl (funext (fun i => ?_))
  change z.2 i + ((k i + l i : ℤ) : ℝ) = z.2 i + (l i : ℝ) + (k i : ℝ)
  push_cast
  ring

local notation "q" => ContinuousCircleQuotient.quotient

private theorem integer_period (g : C(B × (ι → ℝ), ℝ))
    (hg : ∀ k z, q (g (shift k z)) = q (g z)) (z₀ : B × (ι → ℝ)) (k : ι → ℤ) :
    ∃ n : ℤ, ∀ z, (n : ℝ) = g (shift k z) - g z := by
  let d : C(B × (ι → ℝ), ℝ) := ⟨fun z => g (shift k z) - g z,
    (g.continuous.comp (continuous_shift k)).sub g.continuous⟩
  have hd (z : B × (ι → ℝ)) : q (d z) = 0 := by
    change ((g (shift k z) - g z : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (hg k z)
  obtain ⟨a, ha, _⟩ := ContinuousCircleQuotientKernel.existsUnique_integer_lift d hd
  refine ⟨a z₀, fun z => ?_⟩
  rw [a.apply_eq_of_preconnectedSpace z₀ z]
  exact ha z

private def value (g : C(B × (ι → ℝ), ℝ))
    (hg : ∀ k z, q (g (shift k z)) = q (g z)) (z₀ : B × (ι → ℝ)) (k : ι → ℤ) : ℤ :=
  Classical.choose (integer_period g hg z₀ k)

private theorem value_apply (g : C(B × (ι → ℝ), ℝ))
    (hg : ∀ k z, q (g (shift k z)) = q (g z)) (z₀ : B × (ι → ℝ)) (k : ι → ℤ)
    (z : B × (ι → ℝ)) : (value g hg z₀ k : ℝ) = g (shift k z) - g z :=
  Classical.choose_spec (integer_period g hg z₀ k) z

/-- The integer periods of a real lift over the torus covering form an
additive homomorphism and do not depend on the point used to compute them. -/
def winding (g : C(B × (ι → ℝ), ℝ))
    (hg : ∀ k z, q (g (shift k z)) = q (g z)) (z₀ : B × (ι → ℝ)) : (ι → ℤ) →+ ℤ where
  toFun := value g hg z₀
  map_zero' := by
    apply Int.cast_injective (α := ℝ)
    rw [value_apply g hg z₀ 0 z₀, Int.cast_zero]
    rw [show shift 0 z₀ = z₀ from Prod.ext rfl (funext (fun i => by simp [shift]))]
    exact sub_self _
  map_add' k l := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add, value_apply g hg z₀ (k+l) z₀,
      value_apply g hg z₀ k (shift l z₀), value_apply g hg z₀ l z₀,
      shift_add]
    ring

theorem winding_apply (g : C(B × (ι → ℝ), ℝ))
    (hg : ∀ k z, q (g (shift k z)) = q (g z)) (z₀ : B × (ι → ℝ)) (k : ι → ℤ)
    (z : B × (ι → ℝ)) : (winding g hg z₀ k : ℝ) = g (shift k z) - g z :=
  value_apply g hg z₀ k z

#print axioms winding_apply

end CodexAIGC.ContinuousTorusPeriods
