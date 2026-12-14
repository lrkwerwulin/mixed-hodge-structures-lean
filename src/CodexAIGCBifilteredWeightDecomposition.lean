import CodexAIGCBifilteredWeightSplitting
noncomputable section
open scoped DirectSum
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredWeightSplitting
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
def reverseLayer (p : ℤ) : Submodule K V := layer W F (-p)
theorem reverseLayer_le_step (p : ℤ) : reverseLayer W F p ≤ W.reverse.step p :=
  layer_le_step W F (-p)
theorem reverseStep_split_layer (p : ℤ) :
    W.reverse.step p = W.reverse.step (p+1) ⊔ reverseLayer W F p := by
  simpa only [IncreasingFiltration.reverse,reverseLayer,neg_add_rev,sub_eq_add_neg,add_comm]
    using step_split_layer W F (-p)
theorem reverseLayer_disjoint_successor (p : ℤ) :
    Disjoint (W.reverse.step (p+1)) (reverseLayer W F p) := by
  simpa only [IncreasingFiltration.reverse,reverseLayer,neg_add_rev,sub_eq_add_neg,add_comm]
    using layer_disjoint_predecessor W F (-p)
theorem reverseStep_eq_iSup_layers (W : IncreasingFiltration K V) (F : DecreasingFiltration K V) (p : ℤ) :
    W.reverse.step p=⨆ r : {r : ℤ // p≤r}, reverseLayer W F r := by
  apply le_antisymm
  · obtain ⟨a,b,ha,hb⟩ := W.reverse.bounded
    by_cases hp : p≤b
    · have hbound : ∀ n : ℤ, n≤b → W.reverse.step n≤⨆ r : {r : ℤ // n≤r}, reverseLayer W F r := by
        apply Int.leInductionDown
        · rw [hb]; exact bot_le
        · intro n hn ih
          rw [reverseStep_split_layer W F (n-1)]
          apply sup_le
          · rw [show n-1+1=n by omega]
            refine ih.trans (iSup_le fun r => ?_)
            exact le_iSup_of_le ⟨r,by omega⟩ le_rfl
          · exact le_iSup_of_le ⟨n-1,le_rfl⟩ le_rfl
      exact hbound p hp
    · have hle : W.reverse.step p≤W.reverse.step b := W.reverse.antitone (by omega)
      rw [hb] at hle
      exact hle.trans bot_le
  · exact iSup_le fun r => (reverseLayer_le_step W F r).trans (W.reverse.antitone r.property)

theorem reverseLayers_span (W : IncreasingFiltration K V) (F : DecreasingFiltration K V) : (⨆ p : ℤ, reverseLayer W F p)=⊤ := by
  obtain ⟨a,b,ha,hb⟩ := W.reverse.bounded
  apply top_unique
  rw [← ha,reverseStep_eq_iSup_layers W F a]
  exact iSup_le fun r => le_iSup (fun p : ℤ => reverseLayer W F p) r.val
/-- Ordered complement layers are genuinely independent, including infinite ambient spaces. -/
theorem reverseLayers_independent (W : IncreasingFiltration K V) (F : DecreasingFiltration K V) : iSupIndep (reverseLayer W F) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert p S hlt ih =>
    intro v hv hsum
    have hnot : p∉S := by intro hp; exact lt_irrefl p (hlt p hp)
    have hr : ∑ j∈S, v j ∈ W.reverse.step (p+1) := by
      apply Submodule.sum_mem
      intro j hj
      exact W.reverse.antitone (show p+1≤j by have := hlt j hj; omega)
        (reverseLayer_le_step W F j (hv j (Finset.mem_insert_of_mem hj)))
    have hp : v p=0 := by
      apply Submodule.disjoint_def.mp (reverseLayer_disjoint_successor W F p).symm _
        (hv p (Finset.mem_insert_self p S))
      rw [Finset.sum_insert hnot] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact Submodule.neg_mem _ hr
    have hrest : ∑ j∈S, v j=0 := by
      rw [Finset.sum_insert hnot,hp,zero_add] at hsum
      exact hsum
    have hz := ih v (fun j hj => hv j (Finset.mem_insert_of_mem hj)) hrest
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hp
    · exact hz j hj


theorem layers_span : (⨆ a : ℤ, layer W F a) = ⊤ := by
  have he : (⨆ a : ℤ, layer W F a) = ⨆ a : ℤ, reverseLayer W F a := by
    apply le_antisymm
    · refine iSup_le fun a => ?_
      exact le_iSup_of_le (-a) (by simpa only [reverseLayer,neg_neg] using (le_rfl : layer W F a ≤ layer W F a))
    · exact iSup_le fun a => le_iSup (layer W F) (-a)
  rw [he,reverseLayers_span]
theorem layers_independent : iSupIndep (layer W F) := by
  simpa only [Function.comp_def,reverseLayer,neg_neg] using
    (reverseLayers_independent W F).comp (fun _ _ h => neg_injective h)
theorem layers_isInternal : DirectSum.IsInternal (layer W F) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨layers_independent W F,layers_span W F⟩
def decompositionEquiv : (⨁ a : ℤ, layer W F a) ≃ₗ[K] V :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (layers_isInternal W F)
@[simp] theorem decompositionEquiv_of (a : ℤ) (x : layer W F a) :
    decompositionEquiv W F (DirectSum.of (fun a : ℤ => layer W F a) a x) = x.val :=
  DirectSum.coeAddMonoidHom_of (layer W F) a x

theorem step_eq_iSup_layers (a : ℤ) :
    W.step a = ⨆ b : {b : ℤ // b≤a}, layer W F b.val := by
  have hh := reverseStep_eq_iSup_layers W F (-a)
  change W.step (-(-a)) = (⨆ r : {r : ℤ // -a≤r}, reverseLayer W F r.val) at hh
  rw [neg_neg] at hh
  rw [hh]
  apply le_antisymm
  · refine iSup_le fun r => ?_
    exact le_iSup (fun b : {b : ℤ // b≤a} => layer W F b.val)
      ⟨-r.val,by have hr:=r.property; omega⟩
  · refine iSup_le fun b => ?_
    simpa only [reverseLayer,neg_neg] using
      le_iSup (fun r : {r : ℤ // -a≤r} => reverseLayer W F r.val)
        ⟨-b.val,by have hb:=b.property; omega⟩
end CodexAIGC.MixedHodge.BifilteredWeightSplitting