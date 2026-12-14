import CodexAIGCKahlerComplexPrimitiveSpectralLayers
import CodexAIGCKahlerCompositeHodgeTypes
import CodexAIGCInvariantDiagonalSubspace
import CodexAIGCEigenbasisSubspace
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The true complexified primitive layers restrict to each actual Hodge
component. This is an actual spectral restriction, not a splitting hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

theorem complexPrimitive_spectral_off_range (b : PairedFrame n M) (k : ℕ) (μ : ℂ)
    (hμ : ∀ r : primitiveLayerIndex n k,(primitiveLayerEigenvalue n k r.val : ℂ) ≠ μ) :
    Module.End.eigenspace ((degreeLefschetzComposite b k).baseChange ℂ) μ = ⊥ := by
  classical
  letI : FiniteDimensional ℝ (ExteriorAlgebra ℝ M) := b.ExteriorAlgebra.finiteDimensional_of_finite
  letI : Finite (primitiveCollectedBasisIndex b k) :=
    (complexPrimitiveCollectedBasis b k).linearIndependent.finite_of_isNoetherian
  letI : Fintype (primitiveCollectedBasisIndex b k) := Fintype.ofFinite _
  rw [eigenbasis_eigenspace_eq_span (complexPrimitiveCollectedBasis b k) _
    (fun i => (primitiveLayerEigenvalue n k i.1.val : ℂ))
    (complexPrimitiveCollectedBasis_spectral b k)]
  have hs : {i : primitiveCollectedBasisIndex b k |
      (primitiveLayerEigenvalue n k i.1.val : ℂ)=μ} = ∅ := by
    ext i
    simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
    exact hμ i.1
  rw [hs,Set.image_empty,Submodule.span_empty]

theorem complexPrimitive_layers_restrict_span (b : PairedFrame n M) (k : ℕ)
    (D : Submodule ℂ (Carrier (⋀[ℝ]^k M)))
    (hD : ∀ x ∈ D,(degreeLefschetzComposite b k).baseChange ℂ x ∈ D) :
    (⨆ r : primitiveLayerIndex n k,D ⊓ complexPrimitiveLayerInDegree b k r)=D := by
  classical
  letI : FiniteDimensional ℝ (ExteriorAlgebra ℝ M) := b.ExteriorAlgebra.finiteDimensional_of_finite
  have h := InvariantDiagonalSubspace.iSup_inf_eigenspace_eq
    (complexPrimitiveCollectedBasis b k) ((degreeLefschetzComposite b k).baseChange ℂ)
    (fun i => (primitiveLayerEigenvalue n k i.1.val : ℂ))
    (complexPrimitiveCollectedBasis_spectral b k) D hD
  apply Eq.trans (b := (⨆ μ : ℂ,D ⊓ Module.End.eigenspace ((degreeLefschetzComposite b k).baseChange ℂ) μ)) ?_ h
  apply le_antisymm
  · refine iSup_le fun r => ?_
    rw [complexPrimitiveLayer_eq_eigenspace]
    exact le_iSup_of_le (primitiveLayerEigenvalue n k r.val : ℂ) le_rfl
  · refine iSup_le fun μ => ?_
    by_cases hr : ∃ r : primitiveLayerIndex n k,(primitiveLayerEigenvalue n k r.val : ℂ)=μ
    · obtain ⟨r,hr⟩ := hr
      rw [← hr,← complexPrimitiveLayer_eq_eigenspace b k r]
      exact le_iSup_of_le r le_rfl
    · have hoff := complexPrimitive_spectral_off_range b k μ (by simpa using hr)
      rw [hoff,inf_bot_eq]
      exact bot_le

theorem complexPrimitive_hodge_layers_span (b : PairedFrame n M) (k : ℕ) (p : ℤ) :
    (⨆ r : primitiveLayerIndex n (k+2),
      ((framePureHodgeStructure b).toFieldPure.exteriorPower (k+2)).component p (((k+2:ℕ):ℤ)-p) ⊓
        complexPrimitiveLayerInDegree b (k+2) r) =
    ((framePureHodgeStructure b).toFieldPure.exteriorPower (k+2)).component p (((k+2:ℕ):ℤ)-p) :=
  complexPrimitive_layers_restrict_span b (k+2) _
    (fun _ hx => degreeLefschetzComposite_mem_component b k p hx)

end CodexAIGC.MixedHodge.KahlerCovectorOperators