import CodexAIGCKahlerPrimitiveHodgeProjections

/-! Genuine primitive layer/Hodge-component intersections are the images of
the correctly shifted primitive components; no intersection equality is an
input hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

theorem degreePrimitiveRaising_mem_component (b : PairedFrame n M) (j r k : ℕ)
    (hk : k=j+2*r) (p : ℤ) {x : Carrier (⋀[ℝ]^j M)}
    (hx : x ∈ exteriorHodgeComponents b j p) :
    (degreePrimitiveRaising b j r k hk).baseChange ℂ x ∈ exteriorHodgeComponents b k (p+r) := by
  have h := degreeLefschetzRaisingPower_mem_component b j r p hx
  have hcast := exteriorDegreeCast_mem_component b (raisingDegree j r) k
    (by rw [raisingDegree_eq,hk]) (p+r) h
  rw [degreePrimitiveRaising,LinearMap.baseChange_comp]
  exact hcast

theorem complexPrimitiveLayer_hodge_intersection_eq_image (b : PairedFrame n M)
    (k : ℕ) (r : primitiveLayerIndex n k) (t : ℕ) (hk : k=(t+2)+2*r.val) (p : ℤ) :
    (((primitiveDegreeInDegree b (t+2)).baseChange ℂ) ⊓
      exteriorHodgeComponents b (t+2) (p-(r.val:ℤ))).map
        ((degreePrimitiveRaising b (t+2) r.val k hk).baseChange ℂ) =
    complexPrimitiveLayerInDegree b k r ⊓ exteriorHodgeComponents b k p := by
  have h := SplitProjection.image_inf_eq
    (exteriorHodgeComponents b (t+2))
    (fun i : ℤ => exteriorHodgeComponents b k (i+(r.val:ℤ)))
    (exteriorHodgeComponents_internal b (t+2))
    (shiftedExteriorHodgeComponents_internal b k (r.val:ℤ))
    ((degreePrimitiveRaising b (t+2) r.val k hk).baseChange ℂ)
    (fun i x hx => degreePrimitiveRaising_mem_component b (t+2) r.val k hk i hx)
    ((primitiveDegreeInDegree b (t+2)).baseChange ℂ)
    (fun i x hx => primitiveDegree_hodgeProjection_mem b t i hx) (p-(r.val:ℤ))
  rw [← complexPrimitiveLayerInDegree_eq_image b k r (t+2) hk] at h
  have hp : p-(r.val:ℤ)+(r.val:ℤ)=p := by omega
  rw [hp] at h
  exact h

end CodexAIGC.MixedHodge.KahlerCovectorOperators