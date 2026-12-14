import CodexAIGCIndependentNatHead

/-! An independent family can be refined by independent families inside
its members. This is a module argument, not distributivity of the lattice. -/
namespace CodexAIGC.MixedHodge
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem independent_refinement {κ : ι → Type*} (A : ι → Submodule K V)
    (hA : iSupIndep A) (B : ∀ i, κ i → Submodule K V)
    (hB : ∀ i, iSupIndep (B i)) (hBA : ∀ i j, B i j ≤ A i) :
    iSupIndep (fun s : Σ i, κ i => B s.1 s.2) := by
  classical
  intro s
  apply Submodule.disjoint_def.mpr
  intro x hx hxrest
  let R := ⨆ j : κ s.1, ⨆ (_ : j ≠ s.2), B s.1 j
  let T := ⨆ i : ι, ⨆ (_ : i ≠ s.1), A i
  have hrest : (⨆ t : Σ i, κ i, ⨆ (_ : t ≠ s), B t.1 t.2) ≤ R ⊔ T := by
    apply iSup_le
    rintro ⟨i, j⟩
    apply iSup_le
    intro hne
    by_cases hi : i = s.1
    · subst i
      have hj : j ≠ s.2 := by intro hj; exact hne (by cases s; simp_all)
      have hle : B s.1 j ≤ R := le_iSup_of_le j (le_iSup_of_le hj le_rfl)
      exact le_trans hle le_sup_left
    · have hle : A i ≤ T := le_iSup_of_le i (le_iSup_of_le hi le_rfl)
      exact le_trans (hBA i j) (le_trans hle le_sup_right)
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp (hrest hxrest)
  have hpA : p ∈ A s.1 := (iSup_le fun j => iSup_le fun _ => hBA s.1 j) hp
  have hqA : q ∈ A s.1 := by
    have he : q = x - p := by rw [← hpq]; abel
    rw [he]
    exact (A s.1).sub_mem (hBA s.1 s.2 hx) hpA
  have hq0 : q = 0 := Submodule.disjoint_def.mp (hA s.1) q hqA hq
  have hxp : x = p := by simpa only [hq0, add_zero] using hpq.symm
  exact Submodule.disjoint_def.mp (hB s.1 s.2) x hx (hxp.symm ▸ hp)

end CodexAIGC.MixedHodge

