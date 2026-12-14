import CodexAIGCPetersSteenbrinkCh05Sec05HodgeScissor

/-!
Peters--Steenbrink, Mixed Hodge Structures, Chapter V, Example 5.58,
printed p. 139, source PDF SHA-256:
d28f5ea33ad500d366b7ee5eb68c8f714c51148a53fe31c9f549c7afcca9a435.

This module formalizes the algebraic deduction of the toric-orbit
Hodge--Euler formula on ACTUAL varieties. It explicitly assumes the
geometric Kunneth/torus input and genuine scheme isomorphisms of each orbit.
It does NOT pretend that arbitrary schemes are algebraic tori, nor that
the canonical torus MHS has already been constructed. The full unconditioned
geometric theorem remains a separate dependency.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

/-- The actual Laurent polynomial uv-1, expressed inside the group
algebra Z[Z^2] used by the compact-support Hodge character. -/
def hodgeEulerOfGm : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  AddMonoidAlgebra.single (1, 1) 1 - 1

/-- Example 5.58: the formula for powers of the algebraic torus,
conditional on the point character and the geometric Kunneth step.
The hypotheses are genuine Hodge-character equalities, not an
uninterpreted assertion that the target formula holds. -/
theorem example_5_58_torus_power
    (D : CompactHodgeTheory) (torus : ℕ → ComplexVariety)
    (hpoint : D.character (torus 0) = 1)
    (hkunneth : ∀ k : ℕ,
      D.character (torus (k + 1)) =
        D.character (torus k) * hodgeEulerOfGm) :
    ∀ k : ℕ, D.character (torus k) = hodgeEulerOfGm ^ k := by
  intro k
  induction k with
  | zero => simpa using hpoint
  | succ k ih =>
      calc
        D.character (torus (k + 1)) =
            D.character (torus k) * hodgeEulerOfGm := hkunneth k
        _ = hodgeEulerOfGm ^ k * hodgeEulerOfGm := by rw [ih]
        _ = hodgeEulerOfGm ^ (k + 1) := by rw [pow_succ]

/-- Example 5.58: a finite toric-orbit stratification, represented by
the actual scissor class of X and by scheme isomorphisms of each stratum
to the indicated genuine torus model, yields the Hodge--Euler sum. -/
theorem example_5_58_toric_orbit_sum
    (D : CompactHodgeTheory) (X : ComplexVariety)
    (n : ℕ) (P : ScissorPartition X n)
    (dim : Fin n → ℕ) (torus : ℕ → ComplexVariety)
    (hiso : ∀ i : Fin n, ∃ e : ComplexVarietyIso,
      e.source = P.strata i ∧ e.target = torus (dim i))
    (hpoint : D.character (torus 0) = 1)
    (hkunneth : ∀ k : ℕ,
      D.character (torus (k + 1)) =
        D.character (torus k) * hodgeEulerOfGm) :
    D.character X =
      ∑ i : Fin n, hodgeEulerOfGm ^ (dim i) := by
  have ht := example_5_58_torus_power D torus hpoint hkunneth
  calc
    D.character X = ∑ i : Fin n, D.character (P.strata i) :=
      corollary_5_57 D X n P
    _ = ∑ i : Fin n, hodgeEulerOfGm ^ dim i := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨e, hsrc, htgt⟩ := hiso i
      calc
        D.character (P.strata i) = D.character e.source := by rw [hsrc]
        _ = D.character e.target := compactHodgeCharacter_iso D e
        _ = D.character (torus (dim i)) := by rw [htgt]
        _ = hodgeEulerOfGm ^ dim i := ht (dim i)

/-- A proof without inherited sorry: assuming a genuine additive Hodge
realization of the actual algebraic scissor quotient and the geometric
Kunneth inputs, the toric-orbit formula follows from the proved
K_0 isomorphism relation and the given scissor partition. -/
theorem example_5_58_toric_sum_from_realization
    (D : CompactHodgeTheory) (X : ComplexVariety)
    (n : ℕ) (P : ScissorPartition X n)
    (dim : Fin n → ℕ) (torus : ℕ → ComplexVariety)
    (Φ : VarietiesGrothendieckGroup →+
      AddMonoidAlgebra ℤ (ℤ × ℤ))
    (hΦ : ∀ Y : ComplexVariety, Φ (varietyClass Y) = D.character Y)
    (hiso : ∀ i : Fin n, ∃ e : ComplexVarietyIso,
      e.source = P.strata i ∧ e.target = torus (dim i))
    (hpoint : D.character (torus 0) = 1)
    (hkunneth : ∀ k : ℕ,
      D.character (torus (k + 1)) =
        D.character (torus k) * hodgeEulerOfGm) :
    D.character X = ∑ i : Fin n, hodgeEulerOfGm ^ dim i := by
  have hStrata : D.character X = ∑ i : Fin n, D.character (P.strata i) := by
    calc
      D.character X = Φ (varietyClass X) := (hΦ X).symm
      _ = Φ (∑ i : Fin n, varietyClass (P.strata i)) := by rw [P.decomposition]
      _ = ∑ i : Fin n, Φ (varietyClass (P.strata i)) := map_sum Φ _ _
      _ = ∑ i : Fin n, D.character (P.strata i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hΦ (P.strata i)
  calc
    D.character X = ∑ i : Fin n, D.character (P.strata i) := hStrata
    _ = ∑ i : Fin n, hodgeEulerOfGm ^ dim i := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨e, hsrc, htgt⟩ := hiso i
      have hc : varietyClass (P.strata i) = varietyClass (torus (dim i)) := by
        calc
          varietyClass (P.strata i) = varietyClass e.source := by rw [hsrc]
          _ = varietyClass e.target := varietyClass_iso e
          _ = varietyClass (torus (dim i)) := by rw [htgt]
      calc
        D.character (P.strata i) = Φ (varietyClass (P.strata i)) := (hΦ _).symm
        _ = Φ (varietyClass (torus (dim i))) := by rw [hc]
        _ = D.character (torus (dim i)) := hΦ _
        _ = hodgeEulerOfGm ^ dim i :=
          example_5_58_torus_power D torus hpoint hkunneth (dim i)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
