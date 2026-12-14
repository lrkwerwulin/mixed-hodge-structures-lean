import CodexAIGCKahlerComplexContractionTypes

/-! Actual complex pair contractions remove one holomorphic and one
antiholomorphic covector. Prepared source awaiting compilation. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

def complexFrameLowering (b : PairedFrame n M) :
    Module.End ℂ (ExteriorAlgebra ℂ (Carrier M)) :=
  ∑ a : Fin n, (2 * Complex.I) •
    (FieldExteriorContraction.contraction ((polarizedFrameBasis b).coord (a,1))).comp
      (FieldExteriorContraction.contraction ((polarizedFrameBasis b).coord (a,0)))

def complexKahlerLowering (b : PairedFrame n M) (k : ℕ) :
    (⋀[ℂ]^(k+2) (Carrier M)) →ₗ[ℂ] (⋀[ℂ]^k (Carrier M)) :=
  ∑ a : Fin n, (2 * Complex.I) •
    (FieldExteriorContraction.degreeContraction ((polarizedFrameBasis b).coord (a,1)) k).comp
      (FieldExteriorContraction.degreeContraction ((polarizedFrameBasis b).coord (a,0)) (k+1))

theorem complexKahlerLowering_coe (b : PairedFrame n M) (k : ℕ)
    (x : ⋀[ℂ]^(k+2) (Carrier M)) :
    (complexKahlerLowering b k x : ExteriorAlgebra ℂ (Carrier M)) =
      complexFrameLowering b x := by
  simp [complexKahlerLowering, complexFrameLowering,
    FieldExteriorContraction.degreeContraction_coe]

variable [FiniteDimensional ℝ M]

/-- The actual pair contraction lowers both Hodge indices by one, as a
consequence of the proved individual coordinate-deletion formula. -/
theorem complexKahlerLowering_mem_component (b : PairedFrame n M) (k : ℕ) (p : ℤ)
    {x : ⋀[ℂ]^(k+2) (Carrier M)} (hx : x ∈ complexExteriorType b (k+2) p) :
    complexKahlerLowering b k x ∈ complexExteriorType b k (p-1) := by
  simp only [complexKahlerLowering, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.smul_mem
  have h1 := polarizedDegreeContraction_type b (a,0) (k+1) p
  have hx1 := h1 (Submodule.mem_map_of_mem hx)
  have h2 := polarizedDegreeContraction_type b (a,1) k (p-1)
  have hx2 := h2 (Submodule.mem_map_of_mem (by
    simpa only [frameIndexType, if_true] using hx1))
  simpa only [frameIndexType, show (1:Fin 2) ≠ 0 by decide, if_false, sub_zero] using hx2

end CodexAIGC.MixedHodge.KahlerCovectorOperators