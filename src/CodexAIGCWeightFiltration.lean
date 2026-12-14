import CodexAIGCFiltration
import CodexAIGCComplexification
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Bounded weight filtrations and their actual scalar extension. -/
noncomputable section
namespace CodexAIGC.MixedHodge

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace IncreasingFiltration

/-- Reindex a weight filtration by `W(r)_n = W_(n+r)`. -/
def shift (W : IncreasingFiltration K V) (r : ℤ) : IncreasingFiltration K V where
  step n := W.step (n + r)
  monotone := fun _ _ h => W.monotone (by omega)
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := W.bounded
    exact ⟨a - r, b - r, by simpa using ha, by simpa using hb⟩

@[simp] theorem shift_step (W : IncreasingFiltration K V) (r n : ℤ) :
    (W.shift r).step n = W.step (n + r) := rfl

/-- A weight filtration concentrated in weight `k`. -/
def concentrated (k : ℤ) : IncreasingFiltration K V where
  step n := if n < k then ⊥ else ⊤
  monotone := by
    intro i j hij
    by_cases hi : i < k
    · simp [hi]
    · have hj : ¬ j < k := by omega
      simp [hi, hj]
  bounded := ⟨k - 1, k, by simp, by simp⟩

@[simp] theorem concentrated_step (k n : ℤ) :
    (concentrated (K := K) (V := V) k).step n = if n < k then ⊥ else ⊤ := rfl

/-- All actual associated graded pieces of a finite-dimensional space are finite-dimensional. -/
theorem graded_finiteDimensional [FiniteDimensional K V]
    (W : IncreasingFiltration K V) (n : ℤ) : FiniteDimensional K (W.Graded n) :=
  inferInstance

end IncreasingFiltration

namespace IncreasingFiltration
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Extend the rational weight subspaces inside the actual space `ℂ ⊗[ℚ] V`. -/
def complexify (W : IncreasingFiltration ℚ V) :
    IncreasingFiltration ℂ (Complexification.Carrier V) where
  step n := (W.step n).baseChange ℂ
  monotone := fun _ _ h => Submodule.baseChange_mono ℂ (W.monotone h)
  bounded := by
    obtain ⟨a, b, ha, hb⟩ := W.bounded
    exact ⟨a, b, by simp [ha], by simp [hb]⟩

@[simp] theorem complexify_step (W : IncreasingFiltration ℚ V) (n : ℤ) :
    W.complexify.step n = (W.step n).baseChange ℂ := rfl

/-- Every complexified rational weight step is invariant under canonical conjugation. -/
@[simp] theorem complexify_self_conjugation (W : IncreasingFiltration ℚ V) (n : ℤ) :
    Complexification.conjSubmodule (W.complexify.step n) = W.complexify.step n :=
  Complexification.conjSubmodule_baseChange (W.step n)

@[simp] theorem complexify_shift_step (W : IncreasingFiltration ℚ V) (r n : ℤ) :
    (W.shift r).complexify.step n = (W.complexify.shift r).step n := rfl

@[simp] theorem complexify_concentrated_step (k n : ℤ) :
    (concentrated (K := ℚ) (V := V) k).complexify.step n =
      (concentrated (K := ℂ) (V := Complexification.Carrier V) k).step n := by
  by_cases h : n < k <;> simp [complexify, concentrated, h]

end IncreasingFiltration

/-- Extension of scalars embeds each rational subspace, by flatness of `ℂ` over `ℚ`. -/
theorem tensorSubspaceEmbedding_injective {V : Type*} [AddCommGroup V] [Module ℚ V]
    (P : Submodule ℚ V) : Function.Injective (P.subtype.baseChange ℂ) :=
  Module.Flat.lTensor_preserves_injective_linearMap P.subtype P.injective_subtype

end CodexAIGC.MixedHodge
