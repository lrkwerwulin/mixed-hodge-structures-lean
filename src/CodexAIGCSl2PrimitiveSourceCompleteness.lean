import CodexAIGCSl2StringIrreducibility
import CodexAIGCSl2PrimitiveKernelWeights

/-! Exact source-facing statements for Lemma 1.22(c,d), derived from
the actual representation and its primitive strings. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V]

namespace PrimitiveWeightVector
variable {w : V} {μ : ℝ} (P : PrimitiveWeightVector (-b) lambda w μ)

include P

theorem book_lowering_raising_power (k : ℕ) :
    ⁅lambda,((raising (V := V) ell)^k) w⁆ =
      ((k:ℝ)*(-μ-(k:ℝ)+1)) • (((raising (V := V) ell)^(k-1)) w) := by
  cases k with
  | zero => simpa only [pow_zero,Module.End.one_apply,Nat.cast_zero,zero_mul,zero_smul]
      using (show ⁅lambda,w⁆=0 from P.primitive)
  | succ n =>
      have h := P.lowering_raising_succ bookBasis_triple n
      change ⁅lambda,((raising (V := V) ell)^(n+1)) w⁆ =
        ((n+1:ℝ)*(-μ-(n:ℝ))) • (((raising (V := V) ell)^n) w) at h
      rw [h]
      congr 1
      push_cast
      ring

variable [FiniteDimensional ℝ V]

theorem book_weight_eq_neg_of_maximal_string (m : ℕ)
    (hm : ((raising (V := V) ell)^m) w≠0)
    (hm1 : ((raising (V := V) ell)^(m+1)) w=0) : μ=-(m:ℝ) := by
  obtain ⟨n,hn⟩ := P.weight_eq_neg_nat bookBasis_triple
  have hmn : m=n := by
    apply le_antisymm
    · by_contra h
      exact hm (P.raising_above_top_zero bookBasis_triple (m := n) (n := m) hn (by omega))
    · by_contra h
      exact P.raising_ne_zero bookBasis_triple (m := n) (n := m+1) hn (by omega) hm1
  simpa only [hmn] using hn

end PrimitiveWeightVector

theorem book_primitive_weight_raising_map_le (m r : ℕ) :
    (bookPrimitiveWeightSpace (V := V) m).map ((raising ell)^r) ≤
      (LieModule.toEnd ℝ RealSl2 V b).eigenspace (-(m:ℝ)+2*(r:ℝ)) := by
  rintro _ ⟨v,hv,rfl⟩
  by_cases hz : v=0
  · rw [hz,map_zero]
    exact Submodule.zero_mem _
  · let P := bookPrimitiveVector hz hv.1 (Module.End.mem_eigenspace_iff.mp hv.2)
    have h := P.raising_weight bookBasis_triple r
    rw [grading_neg_b_apply] at h
    exact Module.End.mem_eigenspace_iff.mpr h

theorem book_primitive_kernel_weight_eq_comap (m : ℕ) :
    (bookPrimitiveWeightSpace (V := V) m).comap (primitiveSpace lambda).subtype=
      bookPrimitiveKernelWeight (V := V) m := by
  rw [← book_primitive_kernel_weight_map_eq]
  exact Submodule.comap_map_eq_of_injective (primitiveSpace lambda).injective_subtype _

variable [FiniteDimensional ℝ V]

theorem book_ambient_primitive_kernel_decomposition :
    DirectSum.IsInternal (fun m =>
      (bookPrimitiveWeightSpace (V := V) m).comap (primitiveSpace lambda).subtype) := by
  have h : (fun m => (bookPrimitiveWeightSpace (V := V) m).comap
      (primitiveSpace lambda).subtype)=bookPrimitiveKernelWeight (V := V) :=
    funext book_primitive_kernel_weight_eq_comap
  rw [h]
  exact book_primitive_kernel_weights_internal

end CodexAIGC.MixedHodge.Sl2Lefschetz


