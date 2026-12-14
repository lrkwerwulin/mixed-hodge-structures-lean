import CodexAIGCSl2FiniteSpectrum

/-! Finite commuting spectral products, independent of any sl2 decomposition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def spectralProduct {ι : Type*} (C : Module.End ℝ V) (s : Finset ι) (μ : ι → ℝ) :
    Module.End ℝ V :=
  s.noncommProd (fun j => spectralFactor C (μ j))
    (fun i _ j _ _ => spectralFactor_commute C (μ i) (μ j))

theorem spectralProduct_eigenvector_zero {ι : Type*} (C : Module.End ℝ V)
    (s : Finset ι) (μ : ι → ℝ) (j : ι) (hj : j∈s)
    (v : V) (hv : C v=μ j • v) : spectralProduct C s μ v=0 := by
  classical
  unfold spectralProduct
  rw [← s.noncommProd_erase_mul hj,Module.End.mul_apply]
  have hf : spectralFactor C (μ j) v=0 := by
    simp only [spectralFactor,LinearMap.sub_apply,LinearMap.smul_apply,
      Module.End.one_apply,hv,sub_self]
  rw [hf,map_zero]

theorem commute_spectralFactor {E C : Module.End ℝ V} (hc : Commute E C) (μ : ℝ) :
    Commute E (spectralFactor C μ) := by
  change E*spectralFactor C μ=spectralFactor C μ*E
  simp only [spectralFactor,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  rw [hc.eq]

theorem commute_spectralProduct {ι : Type*} {E C : Module.End ℝ V}
    (hc : Commute E C) (s : Finset ι) (μ : ι → ℝ) :
    Commute E (spectralProduct C s μ) :=
  s.noncommProd_commute _ _ E (fun j _ => commute_spectralFactor hc (μ j))

end CodexAIGC.MixedHodge.Sl2Lefschetz
