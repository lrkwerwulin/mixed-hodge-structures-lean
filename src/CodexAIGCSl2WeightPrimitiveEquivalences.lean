import CodexAIGCSl2WeightPrimitiveDecomposition
import CodexAIGCSl2AmbientPrimitiveCoefficients

/-! The actual power-induced bijection from primitive weight vectors onto
each summand in the book's fixed-weight primitive decomposition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

theorem book_weightPrimitiveLayer_injective (μ : ℝ) (r : ℕ) (hr : μ≤(r:ℝ)) :
    Function.Injective (((raising (V := V) ell)^r).comp
      (primitiveSpace (V := V) lambda ⊓
        (LieModule.toEnd ℝ RealSl2 V b).eigenspace (μ-2*(r:ℝ))).subtype) := by
  intro x y hxy
  apply Subtype.ext
  by_contra hne
  let z : ↥(primitiveSpace (V := V) lambda ⊓
      (LieModule.toEnd ℝ RealSl2 V b).eigenspace (μ-2*(r:ℝ))) := x-y
  have hz : z.val≠0 := sub_ne_zero.mpr hne
  let P := bookPrimitiveVector hz z.property.1
    (Module.End.mem_eigenspace_iff.mp z.property.2)
  obtain ⟨m,hm⟩ := P.weight_eq_neg_nat bookBasis_triple
  have hmr : (r:ℝ)≤(m:ℝ) := by linarith
  apply P.raising_ne_zero bookBasis_triple hm (by exact_mod_cast hmr)
  change ((raising ell)^r) ((x:V)-(y:V))=0
  rw [map_sub]
  exact sub_eq_zero.mpr hxy

def bookWeightPrimitiveLayerEquiv (μ : ℝ) (r : ℕ) (hr : μ≤(r:ℝ)) :
    ↥(primitiveSpace (V := V) lambda ⊓
      (LieModule.toEnd ℝ RealSl2 V b).eigenspace (μ-2*(r:ℝ))) ≃ₗ[ℝ]
        bookWeightPrimitiveLayer (V := V) μ r :=
  restrictedImageEquiv ((raising ell)^r) _ (book_weightPrimitiveLayer_injective μ r hr)

@[simp] theorem bookWeightPrimitiveLayerEquiv_coe (μ : ℝ) (r : ℕ) (hr : μ≤(r:ℝ))
    (v : ↥(primitiveSpace (V := V) lambda ⊓
      (LieModule.toEnd ℝ RealSl2 V b).eigenspace (μ-2*(r:ℝ)))) :
    (bookWeightPrimitiveLayerEquiv μ r hr v : V)=((raising (V := V) ell)^r) (v : V) :=
  restrictedImageEquiv_coe _ _ _ _

end CodexAIGC.MixedHodge.Sl2Lefschetz
