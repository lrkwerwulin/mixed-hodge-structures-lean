import CodexAIGCLogarithmicMonomialRealization
import CodexAIGCLogarithmicWeightChartExpansion
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.LogarithmicCoordinateTuple

open MixedHodge.PetersSteenbrink.Ch04 LogarithmicMonomialRealization
  LogarithmicWeightChartExpansion AlternatingCoordinateWedgeCoefficient

variable {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space} {x : X.space}
  {c : AdaptedChart D x}

theorem append_left {q : ℕ} (J : Fin q → Fin X.dimension) (i : Fin q) :
    ∀ (n : ℕ) (K : Fin n → Fin c.branches),
      appendCoordinates c J n K (Fin.castAdd n i) = J i := by
  intro n
  induction n with
  | zero =>
    intro K
    rfl
  | succ n ih =>
    intro K
    simp only [appendCoordinates, ← Fin.castSucc_castAdd, Fin.snoc_castSucc]
    exact ih (Fin.init K)

theorem append_right {q : ℕ} (J : Fin q → Fin X.dimension) :
    ∀ (n : ℕ) (K : Fin n → Fin c.branches) (i : Fin n),
      appendCoordinates c J n K (Fin.natAdd q i) = Fin.castLE c.branches_le (K i) := by
  intro n
  induction n with
  | zero =>
    intro K i
    exact Fin.elim0 i
  | succ n ih =>
    intro K i
    refine Fin.lastCases ?_ (fun r => ?_) i
    · have h : Fin.natAdd q (Fin.last n) = Fin.last (q+n) := Fin.ext rfl
      rw [h]
      exact Fin.snoc_last _ _
    · simp only [Fin.natAdd_castSucc, appendCoordinates, Fin.snoc_castSucc]
      exact ih (Fin.init K) r

/-- Reorder an injective coordinate tuple by placing the chosen logarithmic
coordinates at its end. The final block enumerates exactly the chosen face. -/
theorem split {p : ℕ} (J : Fin p → Fin X.dimension) (hJ : Function.Injective J)
    (A : Finset (Fin X.dimension)) (hA : A ⊆ tupleBranches c J) :
    ∃ (q : ℕ) (e : Fin q ⊕ Fin A.card ≃ Fin p) (a : Fin A.card ≃ ↥A)
      (K : Fin A.card → Fin c.branches),
      (∀ i, Fin.castLE c.branches_le (K i) = (a i : Fin X.dimension)) ∧
      (∀ i, J (e (Sum.inr i)) = (a i : Fin X.dimension)) := by
  classical
  let I := {i : Fin p // J i ∈ A}
  let R := {i : Fin p // J i ∉ A}
  let u : I → ↥A := fun i => ⟨J i, i.property⟩
  have hu : Function.Bijective u := by
    refine ⟨fun a b h => Subtype.ext (hJ (congrArg Subtype.val h)), ?_⟩
    intro a
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (hA a.property)).1
    exact ⟨⟨i, hi ▸ a.property⟩, Subtype.ext hi⟩
  let E := Equiv.ofBijective u hu
  let a : Fin A.card ≃ ↥A := (Finset.equivFin A).symm
  let eK : Fin A.card ≃ I := a.trans E.symm
  let eR := (Fintype.equivFin R).symm
  let e := ((Equiv.sumComm _ _).trans (Equiv.sumCongr eK eR)).trans
    (Equiv.sumCompl (fun i : Fin p => J i ∈ A))
  let K (i : Fin A.card) : Fin c.branches :=
    ⟨(a i : Fin X.dimension).val, (Finset.mem_filter.1 (hA (a i).property)).2⟩
  refine ⟨Fintype.card R, e, a, K, fun _ => Fin.ext rfl, fun i => ?_⟩
  change (u (E.symm (a i)) : Fin X.dimension) = (a i : Fin X.dimension)
  exact congrArg Subtype.val (E.apply_symm_apply (a i))

#print axioms append_left
#print axioms append_right
#print axioms split

end CodexAIGC.LogarithmicCoordinateTuple
