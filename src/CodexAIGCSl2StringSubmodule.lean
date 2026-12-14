import CodexAIGCSl2StringBasis

/-! Primitive strings are actual subrepresentations of the matrix Lie algebra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

namespace PrimitiveWeightVector

def bookStringSubmodule {w : V} {μ : ℝ}
    (P : PrimitiveWeightVector (-b) lambda w μ)
    (m : ℕ) (hm : μ=-(m:ℝ)) : LieSubmodule ℝ RealSl2 V where
  toSubmodule := stringSpace (f := ell) (w := w) m
  lie_mem := by
    intro X v hv
    have hL : ⁅ell,v⁆ ∈ stringSpace (f := ell) (w := w) m :=
      P.raising_stringSpace_le bookBasis_triple m hm (Submodule.mem_map_of_mem hv)
    have hΛ : ⁅lambda,v⁆ ∈ stringSpace (f := ell) (w := w) m :=
      P.lowering_stringSpace_le bookBasis_triple m hm (Submodule.mem_map_of_mem hv)
    have hB : ⁅b,v⁆ ∈ stringSpace (f := ell) (w := w) m := by
      rw [← grading_neg_b_apply]
      exact P.grading_stringSpace_le bookBasis_triple m (Submodule.mem_map_of_mem hv)
    rw [bookBasis_expansion X]
    simp only [add_lie,smul_lie]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hL) (Submodule.smul_mem _ _ hΛ))
      (Submodule.smul_mem _ _ hB)

@[simp] theorem bookStringSubmodule_toSubmodule {w : V} {μ : ℝ}
    (P : PrimitiveWeightVector (-b) lambda w μ) (m : ℕ) (hm : μ=-(m:ℝ)) :
    (P.bookStringSubmodule m hm).toSubmodule = stringSpace (f := ell) (w := w) m := rfl

end PrimitiveWeightVector
end CodexAIGC.MixedHodge.Sl2Lefschetz
