import CodexAIGCSl2Nilpotency

/-! A finite product of distinct linear factors annihilating an operator gives
its actual eigenspace decomposition over the original field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def spectralFactor (H : Module.End ℝ V) (μ : ℝ) : Module.End ℝ V :=
  H - μ • 1

omit [FiniteDimensional ℝ V] in
theorem spectralFactor_commute (H : Module.End ℝ V) (μ ν : ℝ) :
    Commute (spectralFactor H μ) (spectralFactor H ν) := by
  change spectralFactor H μ * spectralFactor H ν = spectralFactor H ν * spectralFactor H μ
  simp only [spectralFactor,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one]
  module

theorem eigenspaces_span_of_factorProduct_zero (H : Module.End ℝ V) (s : Finset ℝ)
    (hz : s.noncommProd (spectralFactor H)
      (fun μ _ ν _ _ => spectralFactor_commute H μ ν)=0) :
    (⨆ μ ∈ s, H.eigenspace μ)=⊤ := by
  have hi : s.SupIndep (fun μ => LinearMap.ker (spectralFactor H μ)) := by
    simpa only [spectralFactor,← Module.End.eigenspace_def]
      using H.eigenspaces_iSupIndep.supIndep' s
  have hk := LinearMap.ker_noncommProd_eq_of_supIndep_ker s
    (fun μ _ ν _ _ => spectralFactor_commute H μ ν) hi
  rw [hz,LinearMap.ker_zero] at hk
  simpa only [spectralFactor,← Module.End.eigenspace_def] using hk.symm

end CodexAIGC.MixedHodge.Sl2Lefschetz
