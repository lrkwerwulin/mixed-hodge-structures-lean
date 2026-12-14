import CodexAIGCSl2BookCasimirSpectrum

/-! A generalized Casimir block has one possible primitive integer weight. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V]

namespace PrimitiveWeightVector

def ambient {N : LieSubmodule ℝ RealSl2 V} {w : N} {μ : ℝ}
    (P : PrimitiveWeightVector (-b) lambda w μ) :
    PrimitiveWeightVector (-b) lambda (w:V) μ where
  ne_zero := by intro h; exact P.ne_zero (Subtype.ext h)
  primitive := congrArg Subtype.val P.primitive
  weight := congrArg Subtype.val P.weight

end PrimitiveWeightVector

theorem book_casimir_block_primitive_weight [FiniteDimensional ℝ V]
    (m : ℕ) (n : ℕ∞) {w : bookCasimirBlock (V := V) (casimirEigenvalue m) n}
    {μ : ℝ} (P : PrimitiveWeightVector (-b) lambda w μ) : μ=-(m:ℝ) := by
  obtain ⟨j,hj⟩ := P.weight_eq_neg_nat bookBasis_triple
  have hc := book_casimir_primitive_nat_apply P.ambient j hj
  have he : (w:V)∈(bookCasimir (V := V)).eigenspace (casimirEigenvalue j) :=
    Module.End.mem_eigenspace_iff.mpr hc
  have hcm : casimirEigenvalue j=casimirEigenvalue m := by
    by_contra hn
    have hz : (w:V)∈(⊥:Submodule ℝ V) :=
      ((bookCasimir (V := V)).disjoint_genEigenspace hn 1 n).le_bot ⟨he,w.property⟩
    exact P.ambient.ne_zero hz
  have hJM : j=m := casimirEigenvalue_injective hcm
  simpa only [hJM] using hj

end CodexAIGC.MixedHodge.Sl2Lefschetz
