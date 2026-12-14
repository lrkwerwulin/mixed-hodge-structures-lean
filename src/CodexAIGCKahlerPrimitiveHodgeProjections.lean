import CodexAIGCKahlerPrimitiveLayerImages
import CodexAIGCSplitProjectionNaturality
import CodexAIGCCoefficientFlatness

/-! True primitive kernels are stable under the actual Hodge projections.
All projection compatibility follows from the actual Lambda type shift. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

def exteriorHodgeComponents (b : PairedFrame n M) (j : ℕ) (p : ℤ) :
    Submodule ℂ (Carrier (⋀[ℝ]^j M)) :=
  ((framePureHodgeStructure b).toFieldPure.exteriorPower j).component p ((j:ℤ)-p)

theorem exteriorHodgeComponents_internal (b : PairedFrame n M) (j : ℕ) :
    DirectSum.IsInternal (exteriorHodgeComponents b j) := by
  change DirectSum.IsInternal (fun p : ℤ =>
    ((framePureHodgeStructure b).toFieldPure.exteriorPower j).component p ((j:ℤ)-p))
  simpa only [mul_one] using
    ((framePureHodgeStructure b).toFieldPure.exteriorPower j).components_isInternal

theorem shiftedExteriorHodgeComponents_internal (b : PairedFrame n M) (j : ℕ) (s : ℤ) :
    DirectSum.IsInternal (fun p : ℤ => exteriorHodgeComponents b j (p+s)) := by
  classical
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact (exteriorHodgeComponents_internal b j).submodule_iSupIndep.comp
      (fun _ _ h => add_right_cancel h)
  · have he := Equiv.iSup_comp (g := exteriorHodgeComponents b j) (Equiv.addRight s)
    exact he.trans (exteriorHodgeComponents_internal b j).submodule_iSup_eq_top

omit [FiniteDimensional ℝ M] in
theorem primitiveDegreeInDegree_eq_typed_kernel (b : PairedFrame n M) (t : ℕ) :
    primitiveDegreeInDegree b (t+2)=LinearMap.ker (degreeLefschetzLowering b t) := by
  rw [primitiveDegreeInDegree_eq_kernel]
  ext x
  simp only [LinearMap.mem_ker,LinearMap.domRestrict_apply]
  constructor
  · intro hx
    apply Subtype.ext
    simpa only [degreeLefschetzLowering_coe,Submodule.coe_zero] using hx
  · intro hx
    have h := congrArg (fun y : ⋀[ℝ]^t M => (y : ExteriorAlgebra ℝ M)) hx
    simpa only [degreeLefschetzLowering_coe,Submodule.coe_zero] using h

omit [FiniteDimensional ℝ M] in
theorem complexPrimitiveDegree_eq_typed_kernel (b : PairedFrame n M) (t : ℕ) :
    (primitiveDegreeInDegree b (t+2)).baseChange ℂ =
      LinearMap.ker ((degreeLefschetzLowering b t).baseChange ℂ) := by
  rw [primitiveDegreeInDegree_eq_typed_kernel]
  change LinearMap.range ((LinearMap.ker (degreeLefschetzLowering b t)).subtype.baseChange ℂ) = _
  exact Coefficient.kernel_embedding_range (K := ℂ) (degreeLefschetzLowering b t)

theorem primitiveDegree_hodgeProjection_mem (b : PairedFrame n M) (t : ℕ) (p : ℤ)
    {x : Carrier (⋀[ℝ]^(t+2) M)} (hx : x ∈ (primitiveDegreeInDegree b (t+2)).baseChange ℂ) :
    SplitProjection.projection (exteriorHodgeComponents b (t+2))
      (exteriorHodgeComponents_internal b (t+2)) p x ∈
        (primitiveDegreeInDegree b (t+2)).baseChange ℂ := by
  rw [complexPrimitiveDegree_eq_typed_kernel] at hx ⊢
  apply SplitProjection.kernel_stable_projection
    (exteriorHodgeComponents b (t+2)) (fun p : ℤ => exteriorHodgeComponents b t (p+(-1)))
    (exteriorHodgeComponents_internal b (t+2)) (shiftedExteriorHodgeComponents_internal b t (-1))
    ((degreeLefschetzLowering b t).baseChange ℂ) ?_ p hx
  intro i y hy
  have h := real_degreeLefschetzLowering_mem_component b t i hy
  have hi : i+(-1)=i-1 := by omega
  simpa only [exteriorHodgeComponents,hi] using h

end CodexAIGC.MixedHodge.KahlerCovectorOperators