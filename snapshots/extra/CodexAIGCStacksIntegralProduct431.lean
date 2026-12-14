import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Order

/-!
Actual fixed-c496 product proof source at Mathlib fab/Lean431.
Source-only draft: independent parent reviews are acceptance dependencies, not result hypotheses.
No regular/Serre/Noetherian or desired decomposition assumption is added.
-/

theorem algebraMap_pi_apply (ι : Type*) (R : ι → Type*) (S : ι → Type*)
    [∀ i, CommSemiring (R i)] [∀ i, Semiring (S i)] [∀ i, Algebra (R i) (S i)]
    (r : ∀ i, R i) (i : ι) :
    (algebraMap (∀ i, R i) (∀ i, S i) r) i = algebraMap (R i) (S i) (r i) :=
  rfl

/-- **Stacks Tag 0CY8 (finite product integral).**
Let `ι` be a finite index type and let `φ_i : R_i → S_i` be ring maps (recorded as the
`Algebra (R i) (S i)` instances). For the product rings `∏ R_i = ∀ i, R i` and
`∏ S_i = ∀ i, S i` with the product algebra structure, an element `s = (s_i)_i` of
`∏ S_i` is integral over `∏ R_i` if and only if each component `s_i` is integral over
`R_i`. -/

theorem isIntegral_pi_iff (ι : Type*) [Finite ι] (R : ι → Type*) (S : ι → Type*)
    [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] [∀ i, Algebra (R i) (S i)]
    (s : ∀ i, S i) :
    IsIntegral (∀ i, R i) s ↔ ∀ i, IsIntegral (R i) (s i) := by
  let : Fintype ι := Fintype.ofFinite ι
  constructor
  · -- forward direction: project a witnessing monic polynomial componentwise, i.e. push the
    -- integrality along the evaluation maps `Pi.evalRingHom R i`, `Pi.evalRingHom S i`, which
    -- form a commuting square with the two structure maps.
    intro hs i
    exact hs.map_of_comp_eq (Pi.evalRingHom R i) (Pi.evalRingHom S i) rfl
  · -- backward direction: assemble a single monic polynomial out of the components
    intro h
    choose f hfmonic hfeval using h
    set D : ℕ := Finset.univ.sup (fun i => (f i).natDegree) with hD
    have hdle : ∀ i, (f i).natDegree ≤ D :=
      fun i => Finset.le_sup (f := fun i => (f i).natDegree) (Finset.mem_univ i)
    set g : ∀ i, Polynomial (R i) := fun i => Polynomial.X ^ (D - (f i).natDegree) * f i with hg
    -- coeff D of g i is 1
    have hgcoeff : ∀ i, (g i).coeff D = 1 := by
      intro i
      have hDeq : (f i).natDegree + (D - (f i).natDegree) = D := by
        have := hdle i; omega
      have hc := Polynomial.coeff_X_pow_mul (f i) (D - (f i).natDegree) (f i).natDegree
      rw [hDeq] at hc
      rw [hg]
      simp only
      rw [hc, (hfmonic i).coeff_natDegree]
    -- natDegree of g i ≤ D
    have hgdeg : ∀ i, (g i).natDegree ≤ D := by
      intro i
      rw [hg]; simp only
      calc (Polynomial.X ^ (D - (f i).natDegree) * f i).natDegree
          ≤ (Polynomial.X ^ (D - (f i).natDegree)).natDegree + (f i).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (D - (f i).natDegree) + (f i).natDegree := by
              gcongr; exact Polynomial.natDegree_X_pow_le _
        _ = D := by have := hdle i; omega
    -- eval₂ of g i at s i is zero
    have hgeval : ∀ i, Polynomial.eval₂ (algebraMap (R i) (S i)) (s i) (g i) = 0 := by
      intro i
      rw [hg]; simp only
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, hfeval i, mul_zero]
    -- assemble the product polynomial
    set c : ℕ → (∀ i, R i) := fun j => fun i => (g i).coeff j with hc
    set F : Polynomial (∀ i, R i) := ∑ j ∈ Finset.range (D + 1), Polynomial.monomial j (c j) with hF
    -- the coefficients of `F`: those of `c` up to degree `D`, and zero beyond
    have hFcoeff : ∀ N, F.coeff N = if N ≤ D then c N else 0 := by
      intro N
      simp [hF, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    -- F maps componentwise to g i
    have hmap : ∀ i, F.map (Pi.evalRingHom R i) = g i := by
      intro i
      ext N
      rw [Polynomial.coeff_map, hFcoeff]
      split_ifs with hN
      · rfl
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hgdeg i; omega)).symm
    have hFmonic : F.Monic := by
      refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one D ?_ ?_
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
        simp [hFcoeff, hN.not_ge]
      · simp [hFcoeff, hc, funext_iff, hgcoeff]
    -- conclude
    refine ⟨F, hFmonic, ?_⟩
    funext i
    change (Pi.evalRingHom S i) (Polynomial.eval₂ (algebraMap (∀ i, R i) (∀ i, S i)) s F)
        = (0 : ∀ i, S i) i
    rw [Polynomial.hom_eval₂]
    have key : (Pi.evalRingHom S i).comp (algebraMap (∀ i, R i) (∀ i, S i))
        = (algebraMap (R i) (S i)).comp (Pi.evalRingHom R i) := rfl
    rw [key]
    have hsi : (Pi.evalRingHom S i) s = s i := rfl
    rw [hsi, ← Polynomial.eval₂_map, hmap i, hgeval i]
    rfl

/-- The `Fin n` formulation matching the source statement: an element
`s = (s_1, …, s_n)` of `∏_i S_i` is integral over `∏_i R_i` if and only if each
component `s_i` is integral over `R_i`.

The source assumes `n ≥ 1`; no such hypothesis is needed, the equivalence holding for
every `n` (for `n = 0` both sides are vacuously true). -/

theorem IsIdempotentElem.isIntegral {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {e : A}
    (he : IsIdempotentElem e) : IsIntegral R e :=
  ⟨Polynomial.X ^ 2 - Polynomial.X,
    Polynomial.monic_X_pow_sub (Polynomial.degree_X_le.trans_lt (by norm_num)),
    by simp [sq, he.eq]⟩

private theorem forall_pi_single_iff {ι : Type*} [DecidableEq ι] {B : ι → Type*}
    [∀ i, Zero (B i)] {P : ∀ i, B i → Prop} (h0 : ∀ i, P i 0) {i : ι} (x : B i) :
    (∀ j, P j (Pi.single i x j)) ↔ P i x := by
  refine ⟨fun h ↦ by simpa using h i, fun h j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa
  · simpa [Pi.single_eq_of_ne hj] using h0 j

section Pi

variable {ι : Type*} {A B : ι → Type*} [∀ i, CommSemiring (A i)] [∀ i, Semiring (B i)]
  [∀ i, Algebra (A i) (B i)]

private theorem injective_algebraMap_pi_iff :
    Function.Injective (algebraMap (∀ i, A i) (∀ i, B i)) ↔
      ∀ i, Function.Injective (algebraMap (A i) (B i)) := by
  have h : ⇑(algebraMap (∀ i, A i) (∀ i, B i)) = Pi.map fun i ↦ ⇑(algebraMap (A i) (B i)) := by
    ext y i
    rw [Pi.map_apply, algebraMap_pi_apply]
  rw [h, Pi.map_injective]

/-- An element of a product algebra lies in the range of the structure map if and only if each of
its components does. -/

private theorem exists_algebraMap_pi_eq_iff (x : ∀ i, B i) :
    (∃ y : ∀ i, A i, algebraMap (∀ i, A i) (∀ i, B i) y = x) ↔
      ∀ i, ∃ y : A i, algebraMap (A i) (B i) y = x i := by
  simp only [funext_iff, algebraMap_pi_apply]
  exact (Classical.skolem (p := fun i y ↦ algebraMap (A i) (B i) y = x i)).symm

/-- An element of `∏ i, B i` supported at a single index `i` lies in the range of the structure
map if and only if its `i`-th coordinate lies in the range of `algebraMap (A i) (B i)`. -/

private theorem exists_algebraMap_eq_pi_single_iff [DecidableEq ι] {i : ι} (x : B i) :
    (∃ y : ∀ j, A j, algebraMap (∀ j, A j) (∀ j, B j) y = Pi.single i x) ↔
      ∃ y : A i, algebraMap (A i) (B i) y = x := by
  rw [exists_algebraMap_pi_eq_iff]
  exact forall_pi_single_iff (P := fun j z ↦ ∃ y : A j, algebraMap (A j) (B j) y = z)
    (fun j ↦ ⟨0, map_zero _⟩) x

end Pi

private theorem isIntegral_pi_single_iff {ι : Type*} [Finite ι] [DecidableEq ι] {R S : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] [∀ i, Algebra (R i) (S i)] {i : ι} {x : S i} :
    IsIntegral (∀ j, R j) (Pi.single i x) ↔ IsIntegral (R i) x := by
  rw [isIntegral_pi_iff]
  exact forall_pi_single_iff (fun _ ↦ isIntegral_zero) x

theorem IsIntegralClosure.pi_iff {ι : Type*} [Finite ι] {R S S' : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] [∀ i, CommSemiring (S' i)]
    [∀ i, Algebra (R i) (S i)] [∀ i, Algebra (S' i) (S i)] :
    IsIntegralClosure (∀ i, S' i) (∀ i, R i) (∀ i, S i) ↔
      ∀ i, IsIntegralClosure (S' i) (R i) (S i) := by
  classical
  constructor
  · -- Test the product statement on the element of `∏ j, S j` supported at the index `i`.
    refine fun H i ↦ ⟨injective_algebraMap_pi_iff.1 H.algebraMap_injective i, fun {x} ↦ ?_⟩
    exact (isIntegral_pi_single_iff (R := R)).symm.trans
      (H.isIntegral_iff.trans (exists_algebraMap_eq_pi_single_iff (A := S') x))
  · refine fun H ↦ ⟨injective_algebraMap_pi_iff.2 fun i ↦ (H i).algebraMap_injective,
      fun {x} ↦ ?_⟩
    rw [isIntegral_pi_iff, exists_algebraMap_pi_eq_iff x]
    exact forall_congr' fun i ↦ (H i).isIntegral_iff

/-- The integral closure of `∏ i, R i` in `∏ i, S i` is `∏ i, S' i` as soon as each `S' i` is the
integral closure of `R i` in `S i`. -/

#print axioms algebraMap_pi_apply
#print axioms isIntegral_pi_iff
#print axioms IsIdempotentElem.isIntegral
#print axioms IsIntegralClosure.pi_iff
