import CodexAIGCSl2Nilpotency

/-! Dimension estimates for nilpotent operators used in primitive decomposition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

def kernelCompositeMap (f g : Module.End K V) :
    LinearMap.ker (f*g) →ₗ[K] LinearMap.ker f :=
  (g.comp (LinearMap.ker (f*g)).subtype).codRestrict (LinearMap.ker f)
    (fun v => v.property)

def kernelCompositeKernelEmbedding (f g : Module.End K V) :
    LinearMap.ker (kernelCompositeMap f g) →ₗ[K] LinearMap.ker g where
  toFun v := ⟨((v:LinearMap.ker (f*g)):V),congrArg Subtype.val v.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional K V] in
theorem kernelCompositeKernelEmbedding_injective (f g : Module.End K V) :
    Function.Injective (kernelCompositeKernelEmbedding f g) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : LinearMap.ker g => (z:V)) h

theorem finrank_ker_mul_le (f g : Module.End K V) :
    Module.finrank K (LinearMap.ker (f*g)) ≤
      Module.finrank K (LinearMap.ker f)+Module.finrank K (LinearMap.ker g) := by
  have hk := LinearMap.finrank_le_finrank_of_injective
    (kernelCompositeKernelEmbedding_injective f g)
  have hr := (LinearMap.range (kernelCompositeMap f g)).finrank_le
  have he := LinearMap.finrank_range_add_finrank_ker (kernelCompositeMap f g)
  omega

theorem finrank_ker_pow_le (E : Module.End K V) (n : ℕ) :
    Module.finrank K (LinearMap.ker (E^n)) ≤
      n * Module.finrank K (LinearMap.ker E) := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    have hh := finrank_ker_mul_le E (E^n)
    rw [← pow_succ'] at hh
    calc
      Module.finrank K (LinearMap.ker (E^(n+1))) ≤
          Module.finrank K (LinearMap.ker E)+
            Module.finrank K (LinearMap.ker (E^n)) := hh
      _ ≤ Module.finrank K (LinearMap.ker E)+
          n*Module.finrank K (LinearMap.ker E) := Nat.add_le_add_left ih _
      _ = (n+1)*Module.finrank K (LinearMap.ker E) := by ring

theorem finrank_le_nilpotency_mul_kernel (E : Module.End K V) (n : ℕ)
    (hn : E^n=0) :
    Module.finrank K V ≤ n*Module.finrank K (LinearMap.ker E) := by
  have hh := finrank_ker_pow_le E n
  rw [hn,LinearMap.ker_zero] at hh
  simpa only [finrank_top] using hh

end CodexAIGC.MixedHodge.Sl2Lefschetz
