import CodexAIGCKahlerPairedFrame
import CodexAIGCEigenbasisSubspace
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! The actual exterior basis diagonalizes the pointwise Cartan operator;
its eigenspaces are actual spans of basis elements of a fixed degree. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

theorem frameDegreeCartan_exteriorBasis (b : PairedFrame n M)
    (s : Finset (Fin n × Fin 2)) :
    frameDegreeCartan b (b.ExteriorAlgebra s) =
      ((s.card : ℝ) - n) • b.ExteriorAlgebra s := by
  let t : Set.powersetCard (Fin n × Fin 2) s.card := ⟨s, rfl⟩
  have hs : b.ExteriorAlgebra s =
      (b.exteriorPower s.card t : ExteriorAlgebra ℝ M) :=
    ExteriorAlgebra.basis_eq_coe_basis b t
  rw [hs]
  exact frameDegreeCartan_degree b s.card _

theorem frameDegreeCartan_eigenspace_span (b : PairedFrame n M) (μ : ℝ) :
    (frameDegreeCartan b).eigenspace μ =
      Submodule.span ℝ (b.ExteriorAlgebra '' {s | (s.card : ℝ) - n = μ}) := by
  exact eigenbasis_eigenspace_eq_span b.ExteriorAlgebra (frameDegreeCartan b)
    (fun s => (s.card : ℝ) - n) (frameDegreeCartan_exteriorBasis b) μ

theorem frame_degree_eq_basis_span (b : PairedFrame n M) (k : ℕ) :
    (⋀[ℝ]^k M) = Submodule.span ℝ (b.ExteriorAlgebra '' {s | s.card = k}) := by
  have hset : Set.range (ExteriorAlgebra.ιMulti_family ℝ k b) =
      b.ExteriorAlgebra '' {s | s.card = k} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, ExteriorAlgebra.basis_apply_powersetCard b t⟩
    · rintro ⟨s, hs, rfl⟩
      let t : Set.powersetCard (Fin n × Fin 2) k := ⟨s, hs⟩
      exact ⟨t, (ExteriorAlgebra.basis_apply_powersetCard b t).symm⟩
  rw [← exteriorPower.ιMulti_family_span_fixedDegree_of_span ℝ (n := k) b.span_eq, hset]

theorem frameDegreeCartan_eigenspace_degree (b : PairedFrame n M) (k : ℕ) :
    (frameDegreeCartan b).eigenspace ((k : ℝ) - n) = (⋀[ℝ]^k M) := by
  have hset : {s : Finset (Fin n × Fin 2) | (s.card : ℝ) - n = (k : ℝ) - n} =
      {s | s.card = k} := by
    ext s
    change ((s.card : ℝ) - n = (k : ℝ) - n) ↔ s.card = k
    constructor
    · intro h
      have hcast : (s.card : ℝ) = (k : ℝ) := by linarith
      exact_mod_cast hcast
    · intro h
      rw [h]
  rw [frameDegreeCartan_eigenspace_span, hset, ← frame_degree_eq_basis_span]
end CodexAIGC.MixedHodge.KahlerCovectorOperators