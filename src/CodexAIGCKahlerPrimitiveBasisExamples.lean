import CodexAIGCKahlerPrimitivePolarizedGenerators
import CodexAIGCKahlerExteriorTypes

/-! Prepared nonzero primitive Hodge covectors coming from actual unitary
polarized wedge basis vectors, as in source Example 1.29. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

omit [FiniteDimensional ℝ M] in
theorem polarized_basis_primitive (b : PairedFrame n M) (k : ℕ)
    (s : Set.powersetCard (Fin n × Fin 2) k)
    (hs : Function.Injective (fun i : Fin k =>
      (Set.powersetCard.ofFinEmbEquiv.symm s i).1)) :
    complexFrameLowering b ((polarizedFrameBasis b).exteriorPower k s)=0 := by
  rw [exteriorPower.basis_apply]
  change complexFrameLowering b (ExteriorAlgebra.ιMulti ℂ k
    (fun i => polarizedFrameBasis b (Set.powersetCard.ofFinEmbEquiv.symm s i)))=0
  exact polarized_wedge_primitive b k _ hs

theorem polarized_basis_nonzero_primitive_type (b : PairedFrame n M) (k : ℕ)
    (s : Set.powersetCard (Fin n × Fin 2) k)
    (hs : Function.Injective (fun i : Fin k =>
      (Set.powersetCard.ofFinEmbEquiv.symm s i).1)) :
    ((polarizedFrameBasis b).exteriorPower k s)≠0 ∧
      ((polarizedFrameBasis b).exteriorPower k s)∈
        complexExteriorType b k (frameExteriorHodgeIndex k s) ∧
      complexFrameLowering b ((polarizedFrameBasis b).exteriorPower k s)=0 :=
  ⟨((polarizedFrameBasis b).exteriorPower k).ne_zero s,
    polarizedExteriorBasis_mem_type b k s,polarized_basis_primitive b k s hs⟩

end CodexAIGC.MixedHodge.KahlerCovectorOperators

