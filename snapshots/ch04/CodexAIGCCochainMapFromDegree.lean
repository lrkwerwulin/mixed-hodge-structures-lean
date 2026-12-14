import Mathlib.Algebra.Homology.HomologicalComplex

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.CochainMapFromDegree

variable {C : Type*} [Category C] [HasZeroMorphisms C]
  {K L : CochainComplex C ℤ} {N : ℕ}

private def component
    (f : ∀ q : ℕ, K.X ((N + q : ℕ) : ℤ) ⟶ L.X ((N + q : ℕ) : ℤ)) (n : ℤ) :
    K.X n ⟶ L.X n :=
  if h : (N : ℤ) ≤ n then
    let q := (n - (N : ℤ)).toNat
    have hn : ((N + q : ℕ) : ℤ) = n := by dsimp only [q]; omega
    eqToHom (congrArg K.X hn.symm) ≫ f q ≫ eqToHom (congrArg L.X hn)
  else 0

private theorem transported_component
    (f : ∀ q : ℕ, K.X ((N + q : ℕ) : ℤ) ⟶ L.X ((N + q : ℕ) : ℤ))
    {q' q : ℕ} (h : q' = q) (k : ((N + q' : ℕ) : ℤ) = ((N + q : ℕ) : ℤ)) :
    eqToHom (congrArg K.X k.symm) ≫ f q' ≫ eqToHom (congrArg L.X k) = f q := by
  cases h
  simp

private theorem component_on
    (f : ∀ q : ℕ, K.X ((N + q : ℕ) : ℤ) ⟶ L.X ((N + q : ℕ) : ℤ)) (q : ℕ) :
    component f ((N + q : ℕ) : ℤ) = f q := by
  have hn : (N : ℤ) ≤ ((N + q : ℕ) : ℤ) := by omega
  have hq : (((N + q : ℕ) : ℤ) - (N : ℤ)).toNat = q := by omega
  simp only [component, dif_pos hn]
  exact transported_component f hq (congrArg (fun n : ℕ => ((N + n : ℕ) : ℤ)) hq)

private theorem component_below
    (f : ∀ q : ℕ, K.X ((N + q : ℕ) : ℤ) ⟶ L.X ((N + q : ℕ) : ℤ))
    {n : ℤ} (h : n < (N : ℤ)) : component f n = 0 :=
  dif_neg (not_le.mpr h)

/-- Extend degreewise maps by zero below the first target degree. The
differential into that degree imposes the additional boundary equation. -/
def map
    (f : ∀ q : ℕ, K.X ((N + q : ℕ) : ℤ) ⟶ L.X ((N + q : ℕ) : ℤ))
    (comm : ∀ q : ℕ,
      K.d ((N + q : ℕ) : ℤ) ((N + q + 1 : ℕ) : ℤ) ≫ f (q + 1) =
        f q ≫ L.d ((N + q : ℕ) : ℤ) ((N + q + 1 : ℕ) : ℤ))
    (boundary : K.d ((N : ℤ) - 1) (N : ℤ) ≫ f 0 = 0) : K ⟶ L where
  f := component f
  comm' i j hij := by
    have hnext : i + 1 = j := hij
    subst j
    by_cases hi : (N : ℤ) ≤ i
    · have hnonneg : 0 ≤ i - (N : ℤ) := by omega
      obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hnonneg
      have h : i = ((N + q : ℕ) : ℤ) := by omega
      subst i
      have hs : ((N + q : ℕ) : ℤ) + 1 = ((N + (q + 1) : ℕ) : ℤ) := by omega
      rw [hs, component_on, component_on]
      exact (comm q).symm
    · rw [component_below f (lt_of_not_ge hi), zero_comp]
      by_cases hj : i + 1 = (N : ℤ)
      · have he : i = (N : ℤ) - 1 := by omega
        rw [hj, he]
        change 0 = K.d ((N : ℤ) - 1) (N : ℤ) ≫ component f ((N + 0 : ℕ) : ℤ)
        rw [component_on]
        exact boundary.symm
      · rw [component_below f (n := i + 1) (by omega), comp_zero]

@[simp]
theorem map_f
    (f : ∀ q : ℕ, K.X ((N + q : ℕ) : ℤ) ⟶ L.X ((N + q : ℕ) : ℤ))
    (comm : ∀ q : ℕ,
      K.d ((N + q : ℕ) : ℤ) ((N + q + 1 : ℕ) : ℤ) ≫ f (q + 1) =
        f q ≫ L.d ((N + q : ℕ) : ℤ) ((N + q + 1 : ℕ) : ℤ))
    (boundary : K.d ((N : ℤ) - 1) (N : ℤ) ≫ f 0 = 0) (q : ℕ) :
    (map f comm boundary).f ((N + q : ℕ) : ℤ) = f q := by
  change component f ((N + q : ℕ) : ℤ) = f q
  exact component_on f q

#print axioms map
#print axioms map_f

end CodexAIGC.CochainMapFromDegree

