import CodexAIGCNativeFilteredCochain
import CodexAIGCRealPureHodge

/-! Prepared, unverified: actual native F reindexing preserves strictness and
shifts the induced cohomology filtration and true opposed weight. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
namespace NativeFilteredCochain
variable {K : Type} [Field K]
def tateReindex (C : NativeFilteredCochain K) (r : ℤ) : NativeFilteredCochain K where
  complex := C.complex
  boundedBelow := C.boundedBelow
  filtration i := (C.filtration i).shift r
  filtration_preserves i j p := C.filtration_preserves i j (p+r)

theorem tateReindex_differentialStrict (C : NativeFilteredCochain K) (r : ℤ)
    (h : C.DifferentialStrict) : (C.tateReindex r).DifferentialStrict := by
  intro n p
  exact h n (p+r)

theorem tateReindex_cohomologyFiltration_step (C : NativeFilteredCochain K)
    (r n p : ℤ) : ((C.tateReindex r).cohomologyFiltration n).step p =
      (C.cohomologyFiltration n).step (p+r) := rfl
end NativeFilteredCochain

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
theorem isRealPure_shift (F : DecreasingFiltration ℂ (RealComplexification.Carrier V))
    (k r : ℤ) (h : IsRealPure k F) : IsRealPure (k-2*r) (F.shift r) := by
  intro p
  change IsCompl (F.step (p+r))
    (RealComplexification.conjSubmodule (F.step ((k-2*r)-p+1+r)))
  rw [show (k-2*r)-p+1+r=k-(p+r)+1 by omega]
  exact h (p+r)

end CodexAIGC.MixedHodge