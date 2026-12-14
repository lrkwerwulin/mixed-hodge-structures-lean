import CodexAIGCFiltration
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Int.Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.DecreasingFiltration
open scoped DirectSum
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def relativeLayer (F : DecreasingFiltration K V) (p : ℤ) : Submodule K (F.step p) :=
  Classical.choose (((F.step (p+1)).comap (F.step p).subtype).exists_isCompl)

theorem relativeLayer_isCompl (F : DecreasingFiltration K V) (p : ℤ) :
    IsCompl ((F.step (p+1)).comap (F.step p).subtype) (F.relativeLayer p) :=
  Classical.choose_spec (((F.step (p+1)).comap (F.step p).subtype).exists_isCompl)

/-- An actual complement layer, chosen inside the p-th filtration step. -/
def layer (F : DecreasingFiltration K V) (p : ℤ) : Submodule K V :=
  (F.relativeLayer p).map (F.step p).subtype

theorem layer_le_step (F : DecreasingFiltration K V) (p : ℤ) : F.layer p ≤ F.step p := by
  rintro x ⟨y,hy,rfl⟩
  exact y.property

theorem step_split_layer (F : DecreasingFiltration K V) (p : ℤ) :
    F.step p=F.step (p+1) ⊔ F.layer p := by
  have h := congrArg (fun P : Submodule K (F.step p) => P.map (F.step p).subtype)
    (F.relativeLayer_isCompl p).sup_eq_top
  rw [Submodule.map_sup,Submodule.map_comap_subtype,
    inf_of_le_right (F.antitone (show p≤p+1 by omega)),Submodule.map_top,Submodule.range_subtype] at h
  exact h.symm

theorem layer_disjoint_successor (F : DecreasingFiltration K V) (p : ℤ) :
    Disjoint (F.step (p+1)) (F.layer p) := by
  have h := Submodule.disjoint_map (F.step p).injective_subtype (F.relativeLayer_isCompl p).disjoint
  simpa only [layer,Submodule.map_comap_subtype,inf_of_le_right (F.antitone (show p≤p+1 by omega))] using h

/-- The actual chosen layers recover every bounded filtration step. -/
theorem step_eq_iSup_layers (F : DecreasingFiltration K V) (p : ℤ) :
    F.step p=⨆ r : {r : ℤ // p≤r}, F.layer r := by
  apply le_antisymm
  · obtain ⟨a,b,ha,hb⟩ := F.bounded
    by_cases hp : p≤b
    · have hbound : ∀ n : ℤ, n≤b → F.step n≤⨆ r : {r : ℤ // n≤r}, F.layer r := by
        apply Int.leInductionDown
        · rw [hb]; exact bot_le
        · intro n hn ih
          rw [F.step_split_layer (n-1)]
          apply sup_le
          · rw [show n-1+1=n by omega]
            refine ih.trans (iSup_le fun r => ?_)
            exact le_iSup_of_le ⟨r,by omega⟩ le_rfl
          · exact le_iSup_of_le ⟨n-1,le_rfl⟩ le_rfl
      exact hbound p hp
    · have hle : F.step p≤F.step b := F.antitone (by omega)
      rw [hb] at hle
      exact hle.trans bot_le
  · exact iSup_le fun r => (F.layer_le_step r).trans (F.antitone r.property)

theorem layers_span (F : DecreasingFiltration K V) : (⨆ p : ℤ, F.layer p)=⊤ := by
  obtain ⟨a,b,ha,hb⟩ := F.bounded
  apply top_unique
  rw [← ha,F.step_eq_iSup_layers a]
  exact iSup_le fun r => le_iSup (fun p : ℤ => F.layer p) r.val
/-- Ordered complement layers are genuinely independent, including infinite ambient spaces. -/
theorem layers_independent (F : DecreasingFiltration K V) : iSupIndep F.layer := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert p S hlt ih =>
    intro v hv hsum
    have hnot : p∉S := by intro hp; exact lt_irrefl p (hlt p hp)
    have hr : ∑ j∈S, v j ∈ F.step (p+1) := by
      apply Submodule.sum_mem
      intro j hj
      exact F.antitone (show p+1≤j by have := hlt j hj; omega)
        (F.layer_le_step j (hv j (Finset.mem_insert_of_mem hj)))
    have hp : v p=0 := by
      apply Submodule.disjoint_def.mp (F.layer_disjoint_successor p).symm _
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

/-- Every bounded filtration admits an actual adapted direct-sum decomposition. -/
theorem layers_isInternal (F : DecreasingFiltration K V) : DirectSum.IsInternal F.layer :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨F.layers_independent,F.layers_span⟩

def decompositionEquiv (F : DecreasingFiltration K V) : (⨁ p : ℤ, F.layer p) ≃ₗ[K] V :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _) F.layers_isInternal

@[simp] theorem decompositionEquiv_of (F : DecreasingFiltration K V) (p : ℤ) (x : F.layer p) :
    F.decompositionEquiv (DirectSum.of (fun p : ℤ => F.layer p) p x)=x.val := by
  change DirectSum.coeLinearMap F.layer (DirectSum.of (fun p : ℤ => F.layer p) p x)=x.val
  exact DirectSum.coeAddMonoidHom_of F.layer p x
end CodexAIGC.MixedHodge.DecreasingFiltration



