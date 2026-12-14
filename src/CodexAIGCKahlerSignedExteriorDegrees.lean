import CodexAIGCKahlerExteriorEigenspaces

/-! Negative covector degrees are actually zero, rather than interpreted
as degree zero through Nat subtraction. This makes the primitive index
k-2r honest for every r. -/
noncomputable section
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

def signedExteriorDegree (M : Type*) [AddCommGroup M] [Module ℝ M] (s : ℤ) :
    Submodule ℝ (ExteriorAlgebra ℝ M) := if 0 ≤ s then (⋀[ℝ]^s.toNat M) else ⊥

@[simp] theorem signedExteriorDegree_nat (k : ℕ) :
    signedExteriorDegree M (k : ℤ) = (⋀[ℝ]^k M) := by
  simp [signedExteriorDegree]

theorem frameDegreeCartan_eigenspace_signedDegree (b : PairedFrame n M) (s : ℤ) :
    (frameDegreeCartan b).eigenspace ((s : ℝ) - n) = signedExteriorDegree M s := by
  by_cases hs : 0 ≤ s
  · have hcast : (s.toNat : ℤ) = s := by omega
    have hreal : (s.toNat : ℝ) = (s : ℝ) := by exact_mod_cast hcast
    rw [signedExteriorDegree, if_pos hs, ← hreal, frameDegreeCartan_eigenspace_degree]
  · rw [signedExteriorDegree, if_neg hs, frameDegreeCartan_eigenspace_span]
    have hset : {t : Finset (Fin n × Fin 2) | (t.card : ℝ) - n = (s : ℝ) - n} = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro ht
      have hsreal : (s : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hs)
      have htpos : (0 : ℝ) ≤ t.card := Nat.cast_nonneg _
      linarith
    rw [hset, Set.image_empty, Submodule.span_empty]

end CodexAIGC.MixedHodge.KahlerCovectorOperators