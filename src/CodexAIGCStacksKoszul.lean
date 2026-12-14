import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-
SPDX-License-Identifier: Apache-2.0
Adapted from AxiomMath/Stacks at c496df0d9beea9deaeabcea8492605f9a0a2313b
Source: https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/RingTheory/Koszul/Defs.lean
The upstream proof is reused under the user's explicit trust instruction (2026-11-17).
Only namespace/import/attribute compatibility changes are intended; Lean 4.31 checks the proof.
-/

noncomputable section
set_option autoImplicit false
open scoped ExteriorAlgebra TensorProduct
open CategoryTheory
namespace CodexAIGC.Stacks.Koszul


universe u v w

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]

/-- The recurrence `ιMulti (n + 1) v = ι (v 0) * ιMulti n (Fin.tail v)` for the
alternating map defining the exterior powers. -/
theorem ιMulti_succ_apply (n : ℕ) (v : Fin (n + 1) → E) :
    ExteriorAlgebra.ιMulti R (n + 1) v
      = ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ιMulti R n (Fin.tail v) :=
  ExteriorAlgebra.ιMulti_succ_apply v

/-- A wedge of `n` vectors lies in the `n`-th exterior power. -/
theorem ιMulti_mem (n : ℕ) (w : Fin n → E) : ExteriorAlgebra.ιMulti R n w ∈ ⋀[R]^n E := by
  rw [← exteriorPower.ιMulti_span_fixedDegree]
  exact Submodule.subset_span ⟨w, rfl⟩

/-- The image of `ExteriorAlgebra.ι` lies in the first exterior power. -/
theorem ι_mem_one (x : E) : ExteriorAlgebra.ι R x ∈ ⋀[R]^1 E := by simp

/-- The Koszul differential attached to `φ : E →ₗ[R] R`: the degree `-1`
antiderivation of `⋀(E)` given by contraction with `φ`, determined by
`φ ⌟ (x ∧ y) = φ x • y - x ∧ (φ ⌟ y)` for `x : E`. -/
noncomputable abbrev contraction (φ : Module.Dual R E) :
    ExteriorAlgebra R E →ₗ[R] ExteriorAlgebra R E := CliffordAlgebra.contractLeft φ

/-- Contraction lowers the exterior degree by one: it maps `⋀^(n+1) E` into `⋀ⁿ E`. -/
theorem contraction_mem (φ : Module.Dual R E) (n : ℕ) {x : ExteriorAlgebra R E}
    (hx : x ∈ ⋀[R]^(n + 1) E) : contraction φ x ∈ ⋀[R]^n E := by
  have key : ∀ (n : ℕ) (v : Fin (n + 1) → E),
      contraction φ (ExteriorAlgebra.ιMulti R (n + 1) v) ∈ ⋀[R]^n E := by
    intro n
    induction n with
    | zero =>
      intro v
      rw [ιMulti_succ_apply, contraction, CliffordAlgebra.contractLeft_ι_mul,
        ExteriorAlgebra.ιMulti_zero_apply, CliffordAlgebra.contractLeft_one, mul_zero, sub_zero]
      have := ExteriorAlgebra.gradedAlgebra R E
      exact Submodule.smul_mem _ _ (SetLike.one_mem_graded _)
    | succ m ih =>
      intro v
      rw [ιMulti_succ_apply, contraction, CliffordAlgebra.contractLeft_ι_mul]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (ιMulti_mem (m + 1) _)) ?_
      have := ExteriorAlgebra.gradedAlgebra R E
      have h := SetLike.mul_mem_graded (ι_mem_one (v 0)) (ih (Fin.tail v))
      rwa [Nat.add_comm 1 m] at h
  rw [← exteriorPower.ιMulti_span_fixedDegree] at hx
  exact (Submodule.span_le (p := (⋀[R]^n E).comap (contraction φ))).mpr
    (by rintro _ ⟨v, rfl⟩; exact key n v) hx

/-- Contraction of a product of `q + 1` vectors in the exterior algebra is the alternating sum
of the products with one factor removed, weighted by the value of the functional at the removed
factor. -/
theorem contraction_ιMulti (φ : Module.Dual R E) (q : ℕ) (v : Fin (q + 1) → E) :
    contraction φ (ExteriorAlgebra.ιMulti R (q + 1) v) =
      ∑ k : Fin (q + 1), ((-1 : R) ^ k.val * φ (v k)) •
        ExteriorAlgebra.ιMulti R q (v ∘ k.succAbove) := by
  induction q with
  | zero =>
    simp [ExteriorAlgebra.ιMulti, CodexAIGC.Stacks.Koszul.contraction,
      CliffordAlgebra.contractLeft_ι, Algebra.algebraMap_eq_smul_one]
  | succ q ih =>
    rw [CodexAIGC.Stacks.Koszul.ιMulti_succ_apply, CodexAIGC.Stacks.Koszul.contraction,
      CliffordAlgebra.contractLeft_ι_mul, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Function.comp_def,
      ← Fin.tail_def]
    rw [sub_eq_add_neg]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [CodexAIGC.Stacks.Koszul.ιMulti_succ_apply]
    simp only [Fin.val_succ, pow_succ, mul_smul,
      mul_neg, neg_mul, mul_smul_comm, Fin.succ_succAbove_zero,
      Fin.succ_succAbove_succ, Fin.tail_def, mul_one, neg_smul]

/-- The graded Koszul differential `⋀^(n+1) E →ₗ[R] ⋀ⁿ E`, the restriction of
`CodexAIGC.Stacks.Koszul.contraction φ` to exterior powers. -/
noncomputable def d (φ : Module.Dual R E) (n : ℕ) : (⋀[R]^(n + 1) E) →ₗ[R] (⋀[R]^n E) :=
  LinearMap.codRestrict _ (contraction φ ∘ₗ (⋀[R]^(n + 1) E).subtype)
    (fun x => contraction_mem φ n x.2)

/-- As an element of `⋀(E)`, the Koszul differential of `x` is the contraction of `x` by `φ`. -/
@[simp]
theorem d_apply_coe (φ : Module.Dual R E) (n : ℕ) (x : ⋀[R]^(n + 1) E) :
    ((d φ n x : ⋀[R]^n E) : ExteriorAlgebra R E) = contraction φ (x : ExteriorAlgebra R E) :=
  rfl

/-- The Koszul differential squares to zero: `d φ n ∘ d φ (n + 1) = 0`. -/
theorem d_comp_d (φ : Module.Dual R E) (n : ℕ) : (d φ n).comp (d φ (n + 1)) = 0 :=
  LinearMap.ext fun x => Subtype.ext <|
    CliffordAlgebra.contractLeft_contractLeft φ (x : ExteriorAlgebra R E)

/-- The Koszul complex `K_•(φ)` of a functional `φ : E →ₗ[R] R`: the chain complex of
`R`-modules with `⋀ⁿ E` in degree `n` and the contraction differential. -/
noncomputable def complex (φ : Module.Dual R E) : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (⋀[R]^n E))
    (fun n => ModuleCat.ofHom (d φ n))
    (fun n => by
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
        d_comp_d])

/-- The differential of `CodexAIGC.Stacks.Koszul.complex φ` from degree `n + 1` to degree `n` is `CodexAIGC.Stacks.Koszul.d φ n`. -/
theorem complex_d (φ : Module.Dual R E) (n : ℕ) :
    (complex φ).d (n + 1) n = ModuleCat.ofHom (d φ n) :=
  ChainComplex.of_d (fun n => ModuleCat.of R (⋀[R]^n E)) (fun n => ModuleCat.ofHom (d φ n)) n

variable {r : ℕ}

/-- The functional `Rʳ →ₗ[R] R` attached to a sequence `f₁, …, f_r` of elements of `R`,
namely `v ↦ ∑ i, vᵢ * fᵢ`; it sends the `i`-th standard basis vector to `fᵢ`. -/
noncomputable def seqDual (f : Fin r → R) : Module.Dual R (Fin r → R) :=
  Fintype.linearCombination R f

/-- `CodexAIGC.Stacks.Koszul.seqDual f` sends `v` to `∑ i, vᵢ * fᵢ`. -/
theorem seqDual_apply (f v : Fin r → R) : seqDual f v = ∑ i, v i * f i := by
  simp [seqDual, Fintype.linearCombination_apply, smul_eq_mul]

/-- `CodexAIGC.Stacks.Koszul.seqDual f` sends `c` times the `i`-th standard basis vector to `c * fᵢ`. -/
theorem seqDual_apply_single (f : Fin r → R) (i : Fin r) (c : R) :
    seqDual f (Pi.single i c) = c * f i := by
  simp [seqDual, smul_eq_mul]

/-- `CodexAIGC.Stacks.Koszul.seqDual f` sends the `i`-th standard basis vector to `fᵢ`. -/
@[simp] theorem seqDual_single (f : Fin r → R) (i : Fin r) :
    seqDual f (Pi.single i 1) = f i := by
  rw [seqDual_apply_single, one_mul]

/-- `CodexAIGC.Stacks.Koszul.seqDual f` is the combination `∑ i, fᵢ • prᵢ` of the coordinate projections of
`Rʳ` weighted by the `fᵢ`. -/
theorem seqDual_eq_sum_smul_proj (f : Fin r → R) :
    seqDual f = ∑ i, f i • (LinearMap.proj i : (Fin r → R) →ₗ[R] R) := by
  refine LinearMap.ext fun v => ?_
  simp [seqDual_apply, LinearMap.sum_apply, mul_comm]

/-- The Koszul complex `K_•(f₁, …, f_r)` of a sequence of elements of `R`: the Koszul
complex of the functional `CodexAIGC.Stacks.Koszul.seqDual f` on `Rʳ`. -/
noncomputable def seqComplex (f : Fin r → R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  complex (seqDual f)

/-- The differential of `CodexAIGC.Stacks.Koszul.seqComplex f` from degree `n + 1` to degree `n` is
`CodexAIGC.Stacks.Koszul.d (CodexAIGC.Stacks.Koszul.seqDual f) n`. -/
theorem seqComplex_d (f : Fin r → R) (n : ℕ) :
    (seqComplex f).d (n + 1) n = ModuleCat.ofHom (d (seqDual f) n) :=
  complex_d (seqDual f) n

/-- The Koszul complex of a sequence of length `r` vanishes in degrees above `r`: there are no
nonzero alternating forms of degree larger than the rank. -/
theorem seqComplex_isZero_of_lt (f : Fin r → R) (j : ℕ) (hj : r < j) :
    Limits.IsZero ((seqComplex f).X j) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton (⋀[R]^j (Fin r → R))
  letI : IsEmpty (Set.powersetCard (Fin r) j) := ⟨fun s => by
    have hs : s.val.card = j := s.property
    have hc := Finset.card_le_univ s.val
    simp only [Fintype.card_fin] at hc
    omega⟩
  exact ((Pi.basisFun R (Fin r)).exteriorPower j).repr.injective.subsingleton

end CodexAIGC.Stacks.Koszul
