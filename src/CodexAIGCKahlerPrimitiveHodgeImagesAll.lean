import CodexAIGCKahlerPrimitiveLowDegrees
import CodexAIGCKahlerPrimitiveHodgeImages

/-! Full low-degree completion of primitive projection stability and the
actual corrected primitive/Hodge image square in every exterior degree. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

theorem degreeLefschetzComposite_low_eq_zero (b : PairedFrame n M) (j : ℕ) (hj : j<2) :
    degreeLefschetzComposite b j=0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx : x ∈ primitiveDegreeInDegree b j := by
    rw [primitiveDegreeInDegree_low_eq_top b j hj]
    trivial
  have hp : frameLefschetzLowering b (x : ExteriorAlgebra ℝ M)=0 := hx.1
  change frameLefschetzRaising b (frameLefschetzLowering b (x : ExteriorAlgebra ℝ M))=0
  rw [hp,map_zero]

variable [FiniteDimensional ℝ M]

theorem degreeLefschetzComposite_mem_component_all (b : PairedFrame n M) (j : ℕ) (p : ℤ)
    {x : Carrier (⋀[ℝ]^j M)} (hx : x ∈ exteriorHodgeComponents b j p) :
    (degreeLefschetzComposite b j).baseChange ℂ x ∈ exteriorHodgeComponents b j p := by
  by_cases hj : j<2
  · rw [degreeLefschetzComposite_low_eq_zero b j hj,LinearMap.baseChange_zero,LinearMap.zero_apply]
    exact (exteriorHodgeComponents b j p).zero_mem
  · obtain ⟨t,ht⟩ : ∃ t,j=t+2 := ⟨j-2,by omega⟩
    subst j
    exact degreeLefschetzComposite_mem_component b t p hx

theorem complexPrimitiveLayer_hodge_intersection_eq_image_all (b : PairedFrame n M)
    (k : ℕ) (r : primitiveLayerIndex n k) (j : ℕ) (hk : k=j+2*r.val) (p : ℤ) :
    (((primitiveDegreeInDegree b j).baseChange ℂ) ⊓
      exteriorHodgeComponents b j (p-(r.val:ℤ))).map
        ((degreePrimitiveRaising b j r.val k hk).baseChange ℂ) =
    complexPrimitiveLayerInDegree b k r ⊓ exteriorHodgeComponents b k p := by
  have h := SplitProjection.image_inf_eq
    (exteriorHodgeComponents b j)
    (fun i : ℤ => exteriorHodgeComponents b k (i+(r.val:ℤ)))
    (exteriorHodgeComponents_internal b j)
    (shiftedExteriorHodgeComponents_internal b k (r.val:ℤ))
    ((degreePrimitiveRaising b j r.val k hk).baseChange ℂ)
    (fun i x hx => degreePrimitiveRaising_mem_component b j r.val k hk i hx)
    ((primitiveDegreeInDegree b j).baseChange ℂ)
    (fun i x hx => primitiveDegree_hodgeProjection_mem_all b j i hx) (p-(r.val:ℤ))
  rw [← complexPrimitiveLayerInDegree_eq_image b k r j hk] at h
  have hp : p-(r.val:ℤ)+(r.val:ℤ)=p := by omega
  rw [hp] at h
  exact h

end CodexAIGC.MixedHodge.KahlerCovectorOperators