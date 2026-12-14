import CodexAIGCSubspaceIndependentMap

/-! Add a disjoint head to an independent natural-number indexed tail. -/
namespace CodexAIGC.MixedHodge
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem nat_iSup_head_tail (A : ℕ → Submodule K V) :
    (⨆ j : ℕ, A j) = A 0 ⊔ ⨆ j : ℕ, A (j + 1) := by
  apply le_antisymm
  · apply iSup_le
    intro j
    cases j with
    | zero => exact le_sup_left
    | succ j => exact le_trans (le_iSup (fun j => A (j + 1)) j) le_sup_right
  · exact sup_le (le_iSup _ 0) (iSup_le fun j => le_iSup _ (j + 1))

theorem independent_nat_head (A : ℕ → Submodule K V)
    (htail : iSupIndep (fun j => A (j + 1)))
    (hhead : Disjoint (A 0) (⨆ j : ℕ, A (j + 1))) : iSupIndep A := by
  intro i
  apply Submodule.disjoint_def.mpr
  intro x hxi hx
  cases i with
  | zero =>
    have hle : (⨆ j : ℕ, ⨆ (_ : j ≠ 0), A j) ≤ ⨆ j : ℕ, A (j + 1) := by
      apply iSup_le
      intro j
      apply iSup_le
      intro hj
      cases j with
      | zero => exact False.elim (hj rfl)
      | succ j => exact le_iSup (fun j => A (j + 1)) j
    exact Submodule.disjoint_def.mp hhead x hxi (hle hx)
  | succ i =>
    let T : Submodule K V := ⨆ j : ℕ, A (j + 1)
    let R : Submodule K V := ⨆ j : ℕ, ⨆ (_ : j ≠ i), A (j + 1)
    have hRT : R ≤ T := iSup_le fun j => iSup_le fun _ => le_iSup (fun j => A (j + 1)) j
    have hothers : (⨆ j : ℕ, ⨆ (_ : j ≠ i + 1), A j) ≤ A 0 ⊔ R := by
      apply iSup_le
      intro j
      apply iSup_le
      intro hj
      cases j with
      | zero => exact le_sup_left
      | succ j =>
        have hji : j ≠ i := by omega
        have hle : A (j + 1) ≤ R := le_iSup_of_le j (le_iSup_of_le hji le_rfl)
        exact le_trans hle le_sup_right
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp (hothers hx)
    have hxT : x ∈ T := (le_iSup (fun j => A (j + 1)) i) hxi
    have hpT : p ∈ T := by
      have he : p = x - q := by rw [← hpq]; abel
      rw [he]
      exact T.sub_mem hxT (hRT hq)
    have hp0 : p = 0 := Submodule.disjoint_def.mp hhead p hp hpT
    have hxq : x = q := by simpa only [hp0, zero_add] using hpq.symm
    have hxR : x ∈ R := hxq.symm ▸ hq
    exact Submodule.disjoint_def.mp (htail i) x hxi hxR

end CodexAIGC.MixedHodge


