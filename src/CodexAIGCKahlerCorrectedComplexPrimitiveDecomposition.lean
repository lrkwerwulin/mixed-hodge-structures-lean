import CodexAIGCKahlerPrimitiveHodgeImagesAll

/-! Corrected complex primitive direct sum on the actual complexification of
real exterior powers: lower degree k-2r and lower type (p-r,q-r), with every
negative degree interpreted as zero. No global harmonic/cohomology claim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

def correctedComplexPrimitiveLayer (b : PairedFrame n M) (k : ℕ) (p : ℤ)
    (r : primitiveLayerIndex n k) : Submodule ℂ (Carrier (⋀[ℝ]^k M)) :=
  if h : 2*r.val ≤ k then
    (((primitiveDegreeInDegree b (k-2*r.val)).baseChange ℂ) ⊓
      exteriorHodgeComponents b (k-2*r.val) (p-(r.val:ℤ))).map
        ((degreePrimitiveRaising b (k-2*r.val) r.val k (by omega)).baseChange ℂ)
  else ⊥

theorem correctedComplexPrimitiveLayer_eq_spectral (b : PairedFrame n M) (k : ℕ)
    (p : ℤ) (r : primitiveLayerIndex n k) :
    correctedComplexPrimitiveLayer b k p r =
      complexPrimitiveLayerInDegree b k r ⊓ exteriorHodgeComponents b k p := by
  by_cases h : 2*r.val ≤ k
  · rw [correctedComplexPrimitiveLayer,dif_pos h]
    exact complexPrimitiveLayer_hodge_intersection_eq_image_all b k r (k-2*r.val) (by omega) p
  · rw [correctedComplexPrimitiveLayer,dif_neg h]
    have hz : framePrimitiveRaisingLayer b k r.val=⊥ :=
      framePrimitiveRaisingLayer_negative b k r.val (by omega)
    simp only [complexPrimitiveLayerInDegree,primitiveLayerInDegree,hz,
      Submodule.comap_bot,Submodule.ker_subtype,Submodule.baseChange_bot,bot_inf_eq]

theorem correctedComplexPrimitive_layers_span (b : PairedFrame n M) (k : ℕ) (p : ℤ) :
    (⨆ r : primitiveLayerIndex n k,correctedComplexPrimitiveLayer b k p r) =
      exteriorHodgeComponents b k p := by
  have he : (fun r : primitiveLayerIndex n k => correctedComplexPrimitiveLayer b k p r) =
      (fun r => exteriorHodgeComponents b k p ⊓ complexPrimitiveLayerInDegree b k r) := by
    funext r
    exact (correctedComplexPrimitiveLayer_eq_spectral b k p r).trans (inf_comm _ _)
  rw [he]
  exact complexPrimitive_layers_restrict_span b k (exteriorHodgeComponents b k p)
    (fun _ hx => degreeLefschetzComposite_mem_component_all b k p hx)

/-- Actual corrected complex primitive direct sum, including low degrees and
all allowed r. Each summand is the actual original L^r of the lower primitive
Hodge component; negative lower degrees contribute zero. -/
theorem correctedComplexPrimitive_decomposition (b : PairedFrame n M) (k : ℕ) (p : ℤ) :
    DirectSum.IsInternal (fun r : primitiveLayerIndex n k =>
      (correctedComplexPrimitiveLayer b k p r).comap (exteriorHodgeComponents b k p).subtype) := by
  classical
  apply relativeSubmodules_internal
  · have h := (complexPrimitiveLayers_internal b k).submodule_iSupIndep.mono
      (fun r => (show correctedComplexPrimitiveLayer b k p r ≤ complexPrimitiveLayerInDegree b k r from
        by rw [correctedComplexPrimitiveLayer_eq_spectral]; exact inf_le_left))
    exact h
  · intro r
    rw [correctedComplexPrimitiveLayer_eq_spectral]
    exact inf_le_right
  · exact correctedComplexPrimitive_layers_span b k p

omit [FiniteDimensional ℝ M] in
 theorem complexPrimitiveDegree_eq_kernel (b : PairedFrame n M) (j : ℕ) :
    (primitiveDegreeInDegree b j).baseChange ℂ =
      LinearMap.ker (((frameLefschetzLowering b).domRestrict (⋀[ℝ]^j M)).baseChange ℂ) := by
  rw [primitiveDegreeInDegree_eq_kernel]
  change LinearMap.range ((LinearMap.ker ((frameLefschetzLowering b).domRestrict (⋀[ℝ]^j M))).subtype.baseChange ℂ) = _
  exact Coefficient.kernel_embedding_range (K := ℂ) _

/-- Explicit corrected source bidegrees. The primitive factor is the actual
kernel of the original Lambda after scalar extension, not an independent
primitive field. -/
theorem correctedComplexPrimitiveLayer_explicit (b : PairedFrame n M) (k : ℕ)
    (p q : ℤ) (hpq : p+q=(k:ℤ)) (r : primitiveLayerIndex n k) (hr : 2*r.val ≤ k) :
    correctedComplexPrimitiveLayer b k p r =
      (LinearMap.ker (((frameLefschetzLowering b).domRestrict (⋀[ℝ]^(k-2*r.val) M)).baseChange ℂ) ⊓
        ((framePureHodgeStructure b).toFieldPure.exteriorPower (k-2*r.val)).component
          (p-(r.val:ℤ)) (q-(r.val:ℤ))).map
        ((degreePrimitiveRaising b (k-2*r.val) r.val k (by omega)).baseChange ℂ) := by
  rw [correctedComplexPrimitiveLayer,dif_pos hr,complexPrimitiveDegree_eq_kernel]
  have hdeg : ((k-2*r.val:ℕ):ℤ)=(k:ℤ)-2*(r.val:ℤ) := by
    rw [Nat.cast_sub hr,Nat.cast_mul]
    norm_num
  have hq : ((k-2*r.val:ℕ):ℤ)-(p-(r.val:ℤ))=q-(r.val:ℤ) := by omega
  simp only [exteriorHodgeComponents,hq]

end CodexAIGC.MixedHodge.KahlerCovectorOperators