import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! The actual positive-definite metric on exterior powers specified by a
finite real frame: its ordered exterior products are orthonormal. This
constructs the local metric used at the start of Chapter 1; independence
of the choice of orthonormal frame and manifold globalization remain separate. -/
noncomputable section
namespace CodexAIGC.MixedHodge.ExteriorFrameMetric
variable {ι M : Type*} [Fintype ι]
  [AddCommGroup M] [Module ℝ M]

def basisMetric (b : Module.Basis ι ℝ M) : M →ₗ[ℝ] M →ₗ[ℝ] ℝ :=
  ∑ i, (b.coord i).smulRight (b.coord i)

theorem basisMetric_apply (b : Module.Basis ι ℝ M) (x y : M) :
    basisMetric b x y = ∑ i, b.repr x i * b.repr y i := by
  simp [basisMetric, Module.Basis.coord_apply]

theorem basisMetric_symmetric (b : Module.Basis ι ℝ M) (x y : M) :
    basisMetric b x y = basisMetric b y x := by
  simp only [basisMetric_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem basisMetric_nonnegative (b : Module.Basis ι ℝ M) (x : M) :
    0 ≤ basisMetric b x x := by
  rw [basisMetric_apply]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

theorem basisMetric_self_eq_zero_iff (b : Module.Basis ι ℝ M) (x : M) :
    basisMetric b x x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    rw [basisMetric_apply] at hx
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_self_nonneg (b.repr x i))).mp hx
    apply b.repr.injective
    ext i
    simpa only [map_zero, Finsupp.zero_apply] using
      (mul_self_eq_zero.mp (h i (Finset.mem_univ i)))
  · rintro rfl
    simp only [map_zero]

theorem basisMetric_positive (b : Module.Basis ι ℝ M) {x : M} (hx : x ≠ 0) :
    0 < basisMetric b x x := by
  exact lt_of_le_of_ne (basisMetric_nonnegative b x)
    (Ne.symm (mt (basisMetric_self_eq_zero_iff b x).mp hx))

@[simp] theorem basisMetric_basis [DecidableEq ι] (b : Module.Basis ι ℝ M) (i j : ι) :
    basisMetric b (b i) (b j) = if i = j then 1 else 0 := by
  classical
  simp [basisMetric_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem basisMetric_unique [DecidableEq ι] (b : Module.Basis ι ℝ M)
    (g : M →ₗ[ℝ] M →ₗ[ℝ] ℝ)
    (hg : ∀ i j, g (b i) (b j) = if i = j then 1 else 0) :
    g = basisMetric b := by
  apply b.ext
  intro i
  apply b.ext
  intro j
  rw [hg, basisMetric_basis]

variable [LinearOrder ι]

def exteriorMetric (b : Module.Basis ι ℝ M) (n : ℕ) :
    (⋀[ℝ]^n M) →ₗ[ℝ] (⋀[ℝ]^n M) →ₗ[ℝ] ℝ :=
  basisMetric (b.exteriorPower n)

theorem exteriorMetric_ordered_products (b : Module.Basis ι ℝ M) (n : ℕ)
    (s t : Set.powersetCard ι n) :
    exteriorMetric b n (exteriorPower.ιMulti_family ℝ n b s)
      (exteriorPower.ιMulti_family ℝ n b t) = if s = t then 1 else 0 := by
  rw [exteriorMetric, ← exteriorPower.basis_apply, ← exteriorPower.basis_apply]
  exact basisMetric_basis _ s t

theorem exteriorMetric_positive (b : Module.Basis ι ℝ M) (n : ℕ)
    {x : ⋀[ℝ]^n M} (hx : x ≠ 0) : 0 < exteriorMetric b n x x :=
  basisMetric_positive (b.exteriorPower n) hx

end CodexAIGC.MixedHodge.ExteriorFrameMetric
