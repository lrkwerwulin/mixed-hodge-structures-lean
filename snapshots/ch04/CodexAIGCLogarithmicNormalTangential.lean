import CodexAIGCLogarithmicNormalNumerator
import CodexAIGCAlternatingCoordinateWedgeCoefficient
import CodexAIGCAnalyticCoordinateFaceRestriction

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.LogarithmicNormalTangential

open AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
  LogarithmicFactorDerivative LogarithmicNormalNumerator
  ComplexAlternatingWedge AnalyticCoordinateFaceRestriction

variable {d q : ℕ}

private theorem vanish_on_coordinates (a : Form d q) :
    ∀ (m : ℕ) (K : Fin m → Fin d) (A : Finset (Fin d)) (J : Fin (q+m) → Fin d),
      Function.Injective J → (∀ r, J r ∉ A) →
      (∀ L : Fin q → Fin d, (∀ r, L r ∉ A) → (∀ r j, L r ≠ K j) →
        a (coordinateTuple L) = 0) →
      appendRegular a m K (coordinateTuple J) = 0 := by
  intro m
  induction m with
  | zero =>
    intro K A J _ hJ h₀
    exact h₀ J hJ (fun _ j => Fin.elim0 j)
  | succ m ih =>
    intro K A J hJ hA h₀
    let j := K (Fin.last m)
    let b := appendRegular a m (Fin.init K)
    change wedge b (RightWedgeAlternatize.one (ContinuousLinearMap.proj j)) (coordinateTuple J) = 0
    by_cases h : ∃ r, J r = j
    · obtain ⟨r,hr⟩ := h
      let L := J ∘ r.succAbove
      have hL (k : Fin (q+m)) : L k ∉ insert j A := by
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · exact r.succAbove_ne k (hJ (h.trans hr.symm))
        · exact hA (r.succAbove k) h
      have h₁ (M : Fin q → Fin d) (hM : ∀ i, M i ∉ insert j A)
          (hk : ∀ i t, M i ≠ (Fin.init K) t) : a (coordinateTuple M) = 0 := by
        apply h₀ M (fun i e => hM i (Finset.mem_insert_of_mem e))
        intro i t
        refine Fin.lastCases ?_ (fun k => hk i k) t
        exact fun e => hM i (Finset.mem_insert.2 (Or.inl e))
      have hb : b (coordinateTuple L) = 0 :=
        ih (Fin.init K) (insert j A) L (hJ.comp Fin.succAbove_right_injective) hL h₁
      rw [wedge_at b j J hJ r hr]
      change (-1 : ℂ)^(q+m) * ((-1 : ℂ)^r.val * b (coordinateTuple L)) = 0
      rw [hb, mul_zero, mul_zero]
    · exact wedge_zero b j J (fun r e => h ⟨r,e⟩)

/-- Wedging a coefficient with all its ordered normal covectors kills it
on each coordinate tuple whenever its tangential restriction is zero. -/
theorem regular_zero {m : ℕ} (a : Form d q) (K : Fin m → Fin d)
    (ha : a.compContinuousLinearMap (project (coordinateSet K)) = 0)
    (J : Fin (q+m) → Fin d) (hJ : Function.Injective J) :
    appendRegular a m K (coordinateTuple J) = 0 := by
  apply vanish_on_coordinates a m K ∅ J hJ (fun _ => Finset.notMem_empty _)
  intro L _ hn
  let P := project (coordinateSet K)
  have hP : P ∘ coordinateTuple L = coordinateTuple L := by
    funext r
    apply project_eq_self
    intro i hi
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.1 hi
    change (Pi.single (L r) (1 : ℂ) : E d) (K k) = 0
    simp [Ne.symm (hn r k)]
  have h := congrArg (fun a : Form d q => a (coordinateTuple L)) ha
  change a (P ∘ coordinateTuple L) = 0 at h
  rwa [hP] at h

#print axioms regular_zero

end CodexAIGC.LogarithmicNormalTangential
