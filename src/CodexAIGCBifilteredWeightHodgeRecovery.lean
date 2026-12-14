import CodexAIGCBifilteredWeightGradedComparison
noncomputable section
namespace CodexAIGC.MixedHodge.BifilteredWeightSplitting
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
theorem hodge_weight_step_eq_iSup_layers (p n : ℤ) :
    F.step p ⊓ W.step n = ⨆ b : {b : ℤ // b≤n}, F.step p ⊓ layer W F b.val := by
  apply le_antisymm
  · obtain ⟨a,c,ha,hc⟩ := W.bounded
    have hup : ∀ m : ℤ, a≤m → F.step p ⊓ W.step m ≤
        ⨆ b : {b : ℤ // b≤m}, F.step p ⊓ layer W F b.val := by
      apply Int.leInduction
      · rw [ha,inf_bot_eq]; exact bot_le
      · intro m hm ih
        rw [hodge_step_split_layer W F p (m+1),show m+1-1=m by omega]
        apply sup_le
        · refine ih.trans (iSup_le fun b => ?_)
          exact le_iSup_of_le ⟨b.val,by have hb:=b.property; omega⟩ le_rfl
        · exact le_iSup_of_le ⟨m+1,le_rfl⟩ le_rfl
    by_cases hn : a≤n
    · exact hup n hn
    · have hz : W.step n≤⊥ := by
        simpa only [ha] using W.monotone (show n≤a by omega)
      exact (inf_le_right.trans hz).trans bot_le
  · exact iSup_le fun b => inf_le_inf_left _
      ((layer_le_step W F b.val).trans (W.monotone b.property))
theorem hodge_step_eq_iSup_layers (p : ℤ) :
    F.step p = ⨆ a : ℤ, F.step p ⊓ layer W F a := by
  obtain ⟨a,b,ha,hb⟩ := W.bounded
  apply le_antisymm
  · have hh := hodge_weight_step_eq_iSup_layers W F p b
    rw [hb,inf_top_eq] at hh
    exact hh.le.trans (iSup_le fun r => le_iSup (fun a => F.step p ⊓ layer W F a) r.val)
  · exact iSup_le fun _ => inf_le_left
end CodexAIGC.MixedHodge.BifilteredWeightSplitting