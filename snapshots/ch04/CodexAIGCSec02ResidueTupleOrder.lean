import CodexAIGCLogarithmicNormalTuple

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.Sec02ResidueTupleOrder

open AlternatingCoordinateExpansion LogarithmicFactorDerivative LogarithmicNormalTuple

variable {d q m : ℕ}

theorem extend_eq_append (v : Fin q → E d) :
    ∀ (m : ℕ) (N : Fin m → Fin d), extendTuple v m N =
      Fin.append v (fun i => (Pi.single (N i) 1 : E d)) := by
  intro m
  induction m with
  | zero =>
    intro N
    rw [Fin.append_right_nil _ _ rfl]
    rfl
  | succ m ih =>
    intro N
    rw [extendTuple, ih, ← Fin.append_snoc]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      rfl

set_option maxHeartbeats 450000 in
/-- Vanishing of the normal contraction is invariant under the order
of the normal basis and under moving the normal block to the left. -/
theorem eval_eq_zero_iff (A : Form d (q + m)) (v : Fin q → E d)
    (N : Fin m → E d) (s : Equiv.Perm (Fin m)) :
    A (Fin.append v N) = 0 ↔
      A (fun i : Fin (q + m) => Fin.append (N ∘ s) v (Fin.cast (Nat.add_comm q m) i)) = 0 := by
  let e : Fin q ⊕ Fin m ≃ Fin (q + m) := finSumFinEquiv
  let f : Fin m ⊕ Fin q ≃ Fin (m + q) := finSumFinEquiv
  let t : Fin (m + q) ≃ Fin (q + m) :=
    f.symm.trans ((Equiv.sumCongr s (Equiv.refl (Fin q))).trans
      ((Equiv.sumComm (Fin m) (Fin q)).trans e))
  let P : Equiv.Perm (Fin (q + m)) := (finCongr (Nat.add_comm q m)).trans t
  have h (j : Fin (m + q)) : Fin.append v N (t j) = Fin.append (N ∘ s) v j := by
    obtain ⟨k, rfl⟩ := f.surjective j
    change Fin.append v N (e (Equiv.sumComm (Fin m) (Fin q)
      (Equiv.sumCongr s (Equiv.refl (Fin q)) (f.symm (f k))))) =
      Fin.append (N ∘ s) v (f k)
    rw [f.symm_apply_apply]
    rcases k with i | i
    · change Fin.append v N (Fin.natAdd q (s i)) =
        Fin.append (N ∘ s) v (Fin.castAdd q i)
      rw [Fin.append_right, Fin.append_left, Function.comp_apply]
    · change Fin.append v N (Fin.castAdd m i) =
        Fin.append (N ∘ s) v (Fin.natAdd m i)
      rw [Fin.append_left, Fin.append_right]
  have htuple : (fun i : Fin (q + m) => Fin.append (N ∘ s) v (Fin.cast (Nat.add_comm q m) i)) =
      Fin.append v N ∘ P := by
    funext i
    exact (h (Fin.cast (Nat.add_comm q m) i)).symm
  rw [htuple]
  change A.toAlternatingMap (Fin.append v N) = 0 ↔
    A.toAlternatingMap (Fin.append v N ∘ P) = 0
  constructor
  · intro hzero
    rw [A.toAlternatingMap.map_perm, hzero, smul_zero]
  · intro hzero
    rw [A.toAlternatingMap.map_congr_perm (Fin.append v N) P, hzero, smul_zero]

/-- Two injective enumerations of a finite normal support differ by a
permutation, even when their cardinalities have been introduced separately. -/
theorem exists_perm_of_support {r : ℕ} (hr : r = m) (N : Fin m → Fin d) (N' : Fin r → Fin d)
    (hi : Function.Injective N')
    (hs : Finset.univ.image N' ⊆ Finset.univ.image N) :
    ∃ s : Equiv.Perm (Fin m), ∀ i : Fin r, N' i = N (s (Fin.cast hr i)) := by
  subst r
  have h (i : Fin m) : ∃ j : Fin m, N' i = N j := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
      (hs (Finset.mem_image_of_mem N' (Finset.mem_univ i)))
    exact ⟨j, hj.symm⟩
  choose f hf using h
  have hfi : Function.Injective f := by
    intro i j hij
    exact hi ((hf i).trans ((congrArg N hij).trans (hf j).symm))
  exact ⟨Equiv.ofBijective f hfi.bijective_of_finite, hf⟩

private theorem cast_eval {p p' : ℕ} (h : p = p') (A : Form d p)
    (v : Fin p' → E d) :
    (cast (congrArg (Form d) h) A) v = A (fun i => v (Fin.cast h i)) := by
  cases h
  rfl

theorem eval_eq_zero_iff_of_card {r : ℕ} (hr : r = m) (hp : q + m = r + q)
    (A : Form d (q + m)) (v : Fin q → E d)
    (N : Fin m → E d) (N' : Fin r → E d) (s : Equiv.Perm (Fin m))
    (hN : ∀ i : Fin r, N' i = N (s (Fin.cast hr i))) :
    A (Fin.append v N) = 0 ↔ (cast (congrArg (Form d) hp) A) (Fin.append N' v) = 0 := by
  subst r
  have h : N' = N ∘ s := by
    funext i
    exact hN i
  rw [h, cast_eval]
  exact eval_eq_zero_iff A v N s

#print axioms extend_eq_append
#print axioms eval_eq_zero_iff
#print axioms exists_perm_of_support
#print axioms eval_eq_zero_iff_of_card

end CodexAIGC.Sec02ResidueTupleOrder
